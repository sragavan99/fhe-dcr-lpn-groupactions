module

public import LevelledHE.Defs.G.Lane
public import Std.Data.TreeMap

/-! # Multilinear multiplication by a residue predicate -/

@[expose] public section

namespace LevelledHE.G

/-- A sparse square-free polynomial whose keys are masks of the monomials' variables.
Bitwise union of the masks reduces multiplication modulo the relations `X_i² = X_i`. -/
abbrev MultilinearPolynomial (R : Type) := Std.TreeMap ℕ R

namespace MultilinearPolynomial

variable {R S : Type}

/-- Accumulate one term, applying the coefficient reduction and dropping a zero coefficient. -/
def addTerm [Zero R] [Add R] [DecidableEq R] (reduce : R → R)
    (p : MultilinearPolynomial R) (mask : ℕ) (coefficient : R) : MultilinearPolynomial R :=
  let value := reduce (p.getD mask 0 + coefficient)
  if value = 0 then p.erase mask else p.insert mask value

/-- Add two sparse polynomials. -/
def add [Zero R] [Add R] [DecidableEq R] (reduce : R → R)
    (p q : MultilinearPolynomial R) : MultilinearPolynomial R :=
  q.foldl (addTerm reduce) p

/-- Multiply two sparse polynomials and keep the result square-free. -/
def mul [Zero R] [Add R] [Mul R] [DecidableEq R] (reduce : R → R)
    (p q : MultilinearPolynomial R) : MultilinearPolynomial R :=
  p.foldl (fun sum I a =>
    q.foldl (fun acc K b => addTerm reduce acc (I ||| K) (a * b)) sum) ∅

/-- Apply a coefficient map taking zero to zero to the stored terms. -/
def mapCoefficients [Zero S] [DecidableEq S] (f : R → S)
    (p : MultilinearPolynomial R) : MultilinearPolynomial S :=
  p.foldl (fun acc mask coefficient =>
    let output := f coefficient
    if output = 0 then acc else acc.insert mask output) ∅

/-- Evaluate at the actor's bits. A monomial is one exactly when its mask is contained in them. -/
def eval [Zero R] [Add R] (p : MultilinearPolynomial R) (actor : ℕ) : R :=
  p.foldl (fun value mask coefficient =>
    if mask &&& actor = mask then value + coefficient else value) 0

/-- The polynomial uses only the first `b` variables and has degree at most `degree`. -/
def Bounded (p : MultilinearPolynomial R) (b degree : ℕ) : Prop :=
  ∀ mask ∈ p.keys, mask < 2 ^ b ∧ (List.range (mask.log2 + 1)).countP mask.testBit ≤ degree

/-- Consecutive powers from zero through `maxPower`, with reduced coefficients. -/
def powers [Zero R] [One R] [Add R] [Mul R] [DecidableEq R] (reduce : R → R)
    (p : MultilinearPolynomial R) (maxPower : ℕ) : Array (MultilinearPolynomial R) :=
  (List.range maxPower).foldl (fun powers i =>
    powers.push (mul reduce (powers[i]?.getD ∅) p)) #[addTerm reduce ∅ 0 1]

end MultilinearPolynomial

/-- A Boolean predicate of one residue of a signed integer linear form. The map on residues
is `𝗊` in `lem:g-predicate`. -/
structure ResiduePredicate (b : ℕ) where
  prime : ℕ
  weights : Fin b → ℤ
  test : Fin prime → Bool

namespace ResiduePredicate

/-- The predicate at an actor's binary digits. -/
def eval {b : ℕ} (predicate : ResiduePredicate b) (actor : ℕ) : Bool :=
  let sum := (List.ofFn fun i => predicate.weights i * P2.bitNat (actor.testBit i.val)).sum
  let residue := res sum predicate.prime
  if h : residue < predicate.prime then predicate.test ⟨residue, h⟩ else false

/-- The Fermat lift `𝒵` in `lem:g-predicate`. The supplied reduction is either the identity
or reduction modulo the final denominator. -/
def fermatLift {b : ℕ} (predicate : ResiduePredicate b) (reduce : ℤ → ℤ) :
    MultilinearPolynomial ℤ :=
  let linear : MultilinearPolynomial ℤ := (List.finRange b).foldl (fun sum i =>
    sum.addTerm reduce (2 ^ i.val) (predicate.weights i)) ∅
  let exponent := predicate.prime - 1
  (List.finRange predicate.prime).foldl (fun sum y =>
    if predicate.test y then
      let shifted := linear.addTerm reduce 0 (-(y.val : ℤ))
      let power := (shifted.powers reduce exponent)[exponent]?.getD ∅
      sum.addTerm reduce 0 1 |>.add reduce (power.mapCoefficients (fun a => reduce (-a)))
    else sum) ∅

end ResiduePredicate

/-- Apply the binomial amplifier `Amp_κ` to an integer polynomial, using power tables for
the input and its complement. -/
def amplifyPredicate (kappa : ℕ) (reduce : ℤ → ℤ) (V : MultilinearPolynomial ℤ) :
    MultilinearPolynomial ℤ :=
  let degree := 2 * kappa - 1
  let complement := (V.mapCoefficients (fun a => reduce (-a))).addTerm reduce 0 1
  let powers := V.powers reduce degree
  let complements := complement.powers reduce degree
  (List.range' kappa (degree + 1 - kappa)).foldl (fun sum t =>
    let left := powers[t]?.getD ∅
    let right := complements[degree - t]?.getD ∅
    let term := left.mul reduce right
    sum.add reduce (term.mapCoefficients fun coefficient =>
      reduce ((degree.choose t : ℤ) * coefficient))) ∅

/-- Round the scaled input coefficients, multiply by the amplified Fermat lift, and divide by
the matching prime power. Reduction of integer coefficients is optional. -/
def multiplyPredicateWith {b : ℕ} (predicate : ResiduePredicate b) (kappa : ℕ)
    (reduce : ℤ → ℤ) (p : MultilinearPolynomial ℚ) : MultilinearPolynomial ℚ :=
  let denominator := predicate.prime ^ kappa
  let rounded := p.mapCoefficients (fun coefficient =>
    reduce (roundDown ((denominator : ℚ) * coefficient)))
  let lift := amplifyPredicate kappa reduce (predicate.fermatLift reduce)
  (rounded.mul reduce lift).mapCoefficients (fun numerator : ℤ => (numerator : ℚ) / denominator)

/-- The exact rounded, lifted product of `lem:g-predicate`, prior to any reduction modulo one
of its coefficients. -/
def multiplyPredicate {b : ℕ} (predicate : ResiduePredicate b) (kappa : ℕ)
    (p : MultilinearPolynomial ℚ) : MultilinearPolynomial ℚ :=
  multiplyPredicateWith predicate kappa id p

end LevelledHE.G
