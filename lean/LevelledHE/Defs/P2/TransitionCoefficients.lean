module

public import LevelledHE.Defs.P2.TransitionData

/-!
# Dictionary coefficients for one gate

Paper-v2 p2_transition.tex at f625dadd, `lem:p2-read-degree`. Sparse multilinear polynomials
are lists of their nonzero monomials. A coefficient table in the auxiliary variable `z` is
materialized at each product. Terms above the needed `z` degree are excluded at every step.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib.Encoding

/-- The two gate functions built from selected lanes. Each operand contributes exactly 201. -/
inductive LaneVoteInput (p : Params) where
  | identity (lanes : Fin 201 → Lane p)
  | nand (left right : Fin 201 → Lane p)

/-- The identity and NAND lane-vote functions at a particular binary LPN key. -/
def LaneVoteInput.read {p : Params} (input : LaneVoteInput p) (s : BinaryKey p.n) : Bool :=
  let vote := fun lanes : Fin 201 → Lane p => majorityBit (List.ofFn fun j => (lanes j).read s)
  match input with
  | .identity lanes => vote lanes
  | .nand left right => !(vote left && vote right)

/-- A sparse polynomial over `F₂`, with each monomial given by its set of variables. -/
abbrev BinaryPolynomial (n : ℕ) := List (Finset (Fin n))

/-- Toggle the coefficient of a monomial in a duplicate-free representation. -/
def BinaryPolynomial.toggle {n : ℕ} (terms : BinaryPolynomial n) (I : Finset (Fin n)) :
    BinaryPolynomial n :=
  if I ∈ terms then terms.erase I else I :: terms

/-- Addition modulo two of two sparse polynomials. -/
def BinaryPolynomial.add {n : ℕ} (left right : BinaryPolynomial n) : BinaryPolynomial n :=
  right.foldl BinaryPolynomial.toggle left

/-- Multilinear multiplication, using union for the product of monomials. -/
def BinaryPolynomial.mul {n : ℕ} (left right : BinaryPolynomial n) : BinaryPolynomial n :=
  left.foldl (fun output I => right.foldl (fun acc K => BinaryPolynomial.toggle acc (I ∪ K)) output) []

/-- The affine polynomial recovered from one row. -/
def BinaryPolynomial.affine {n : ℕ} (row : BinaryRow n) : BinaryPolynomial n :=
  (if row.b then [∅] else []) ++
    (List.finRange n).filterMap fun j => if row.a j then some {j} else none

/-- Multiply a coefficient table by `1 + factor * z^weight`, up to the given maximum exponent. -/
def multiplyReadFactor {n : ℕ} (maxExponent weight : ℕ) (factor : BinaryPolynomial n)
    (coefficients : Array (BinaryPolynomial n)) : Array (BinaryPolynomial n) :=
  Array.ofFn fun j : Fin (maxExponent + 1) =>
    let old := coefficients[j.val]?.getD []
    if weight ≤ j.val then
      BinaryPolynomial.add old (BinaryPolynomial.mul factor (coefficients[j.val - weight]?.getD []))
    else old

/-- The parity of a binomial coefficient, by expanding `(1+z)^t` into its binary-weight factors. -/
def binomialParity (t r : ℕ) : Bool := decide (r &&& t = r)

/-- Compute the lane read polynomial from the coefficient at `q/2` of the truncated row product.
The starting coefficient table is that of `(1+z)^(q/4 - theta mod q)`. -/
def laneReadPolynomial (n gridBits d theta : ℕ) (outcome : Bool)
    (records : Fin d → Fin gridBits → BinaryRow n) : BinaryPolynomial n :=
  let q : ℕ := 2 ^ gridBits
  let target := q / 2
  let offset := res ((q / 4 : ℕ) - (theta : ℤ)) q
  let coefficients := Array.ofFn fun j : Fin (target + 1) =>
    if binomialParity offset j.val then [∅] else []
  let updated := (List.finRange d).foldl (fun table i =>
    (List.finRange gridBits).foldl (fun acc k =>
      multiplyReadFactor target (2 ^ k.val) (BinaryPolynomial.affine (records i k)) acc) table)
    coefficients
  let polynomial := updated[target]?.getD []
  if outcome then BinaryPolynomial.toggle polynomial ∅ else polynomial

/-- Solve the triangular binomial system for the coefficients of the majority in the elementary
symmetric basis, starting at input weight zero. -/
def majoritySymmetricCoefficients (m : ℕ) : Array Bool :=
  (List.range (m + 1)).foldl (fun coefficients t =>
    let lower := (List.range t).foldl (fun sum r =>
      sum ^^ (binomialParity t r && coefficients[r]?.getD false)) false
    coefficients.push (decide (m < 2 * t) ^^ lower)) #[]

/-- Substitute read polynomials into majority using the elementary symmetric coefficients. -/
def majorityReadPolynomial {n : ℕ} (reads : List (BinaryPolynomial n)) : BinaryPolynomial n :=
  let m := reads.length
  let elementary := reads.foldl (fun acc read => multiplyReadFactor m 1 read acc)
    (Array.ofFn fun j : Fin (m + 1) => if j.val = 0 then [∅] else [])
  let coefficients := majoritySymmetricCoefficients m
  (List.range (m + 1)).foldl (fun acc j =>
    if coefficients[j]?.getD false then BinaryPolynomial.add acc (elementary[j]?.getD []) else acc)
    []

/-- The input encoding needs only dimensions, the NAND flag and lane data. The lexicographic
monomial dictionary is computed from `n` and `2^gridBits`. -/
abbrev CoefficientInput := ℕ × ℕ × ℕ × Bool × List Bool

/-- Binary dimension encodings, with framing as in Part I. -/
def encCoefficientInput : CoefficientInput ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat (encProd encBool encBits)))

/-- The encoded input to the one uniform coefficient algorithm. -/
def LaneVoteInput.coefficientInput {p : Params} (input : LaneVoteInput p) : CoefficientInput :=
  match input with
  | .identity lanes => (p.n, p.qBits, p.d, false, (List.ofFn fun j => (lanes j).word).flatten)
  | .nand left right => (p.n, p.qBits, p.d, true,
      (List.ofFn fun j => (left j).word).flatten ++ (List.ofFn fun j => (right j).word).flatten)

/-- Read one lane from its fixed-width position in the coefficient algorithm's input. -/
def lanePolynomialFromWord (n gridBits d laneIndex : ℕ) (word : List Bool) : BinaryPolynomial n :=
  let width := 1 + (1 + d * (n + 1)) * gridBits
  let start := laneIndex * width
  let theta := natOfBits ((word.drop start).take gridBits)
  let outcome := word[start + gridBits]?.getD false
  laneReadPolynomial n gridBits d theta outcome fun i k =>
    let row := start + gridBits + 1 + (i.val * gridBits + k.val) * (n + 1)
    ⟨fun j => word[row + j.val]?.getD false, word[row + n]?.getD false⟩

/-- The gate's coefficient algorithm, emitting one bit per monomial in the public order. -/
def dictionaryCoefficientWord (input : CoefficientInput) : List Bool :=
  let (n, gridBits, d, nand, word) := input
  let first := majorityReadPolynomial ((List.range 201).map fun j =>
    lanePolynomialFromWord n gridBits d j word)
  let polynomial := if nand then
    let second := majorityReadPolynomial ((List.range 201).map fun j =>
      lanePolynomialFromWord n gridBits d (201 + j) word)
    BinaryPolynomial.toggle (BinaryPolynomial.mul first second) ∅
  else first
  (monomialDictionaryList n (201 * 2 ^ gridBits)).map fun I => decide (I ∈ polynomial)

/-- The coefficients on the ordered dictionary slots used by one gate of Eval. -/
def dictionaryCoefficients (p : Params) (input : LaneVoteInput p) : Fin p.dictionaryList.length → Bool :=
  let coefficients := dictionaryCoefficientWord input.coefficientInput
  fun j => coefficients[j.val]?.getD false

/-- The set represented by a dictionary coefficient vector. -/
def selectedMonomials (p : Params) (coefficients : Fin p.dictionaryList.length → Bool) :
    Finset (Finset (Fin p.n)) :=
  ((List.finRange p.dictionaryList.length).filterMap fun j =>
    if coefficients j then some (p.dictionaryList.get j) else none).toFinset

/-- Select only the action pairs whose monomial coefficients are one, in dictionary order. -/
def selectActionPairs (p : Params) {X : Type} (coefficients : Fin p.dictionaryList.length → Bool)
    (pairs : PairTable p X) : List (PointPair X) :=
  (List.finRange p.dictionaryList.length).filterMap fun j =>
    if coefficients j then some (pairs j) else none

/-- A selected list fits in a register reserved for all dictionary entries. -/
theorem selectActionPairs_length_le (p : Params) {X : Type}
    (coefficients : Fin p.dictionaryList.length → Bool) (pairs : PairTable p X) :
    (selectActionPairs p coefficients pairs).length ≤ p.dictionaryList.length := by
  unfold selectActionPairs
  exact (List.length_filterMap_le _ _).trans_eq List.length_finRange

end LevelledHE.P2

end
