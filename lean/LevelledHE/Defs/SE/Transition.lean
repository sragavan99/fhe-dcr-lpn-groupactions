module

public import LevelledHE.Defs.SE.Pairs
public import LevelledHE.Defs.SE.Params
public import LevelledHE.Defs.SE.Samplers
public import LevelledHE.Defs.Transition
public import LevelledHE.Lib.TransitionAlt.ChecksumMachine

/-!
# Short-exponent transition tables and reads

A transition table encrypts monomials of the source exponent bits under the target
exponent. Decryption as a polynomial uses one fixed public factor and one selectable
factor for each source exponent bit.
-/

@[expose] public section

namespace LevelledHE.SE

open MvPolynomial
open scoped BigOperators

/-- `def:se-multilinear`, short-exponent write-up s6_read.tex at a7d4e8d8.
The true point of an exponent is its vector of bits, least significant first. The
multilinear polynomial and its coefficients use `LevelledHE.multilinearOf` and
`LevelledHE.mobiusCoeff` with the variables `Fin ell`. A degree bound
`totalDegree ≤ D` states that coefficients indexed by sets of cardinality greater
than `D` vanish, including for the zero function. -/
def truePoint {ell : ℕ} (x : ℕ) (i : Fin ell) : Bool := x.testBit i.val

/-- The monomial in the bits of `x` at the subset `I`. -/
def monomialValue {ell : ℕ} (x : ℕ) (I : Finset (Fin ell)) : ℕ :=
  ∏ i ∈ I, (truePoint x i).toNat

/-- Evaluation of the dictionary-restricted Möbius expansion at a Boolean point. -/
def dictionaryValue {π : TransitionParams} {A : Type*} [CommRing A]
    (F : (Var π → Bool) → A) (z : Var π → Bool) : A :=
  ∑ I ∈ dictionary π, LevelledHE.mobiusCoeff F I * (∏ i ∈ I, if z i then 1 else 0)

/-- `def:se-table`, short-exponent write-up s5_pairs.tex at a7d4e8d8.
The public part of a transition table has the common modulus and a pair for each dictionary
monomial. Only entries indexed by the dictionary are read. -/
structure TransitionPublic (π : TransitionParams) where
  N : ℕ
  monomials : Finset (Var π) → Pair

/-- A transition table together with the exponents it relates. -/
structure TransitionKey (π : TransitionParams) where
  pub : TransitionPublic π
  src : ℕ
  dst : ℕ

/-- Validity of a transition table from `src` to `dst`, allowing equal exponents. -/
structure TransitionKey.Valid {π : TransitionParams} (key : TransitionKey π) : Prop where
  modulus : IsKeyModulus π key.pub.N
  src_lt : key.src < 2 ^ π.ell
  dst_lt : key.dst < 2 ^ π.ell
  monomial_plaintext : ∀ I ∈ dictionary π,
    IsPairPlaintext key.pub.N key.dst (key.pub.monomials I) (monomialValue key.src I)

/-- The transition table in public dictionary order. -/
structure TransitionData where
  N : ℕ
  monomials : List Pair
  deriving Inhabited

/-- Read public table entries in dictionary order, reducing key residues modulo `N²`.
The identity pair is the default for a missing entry. -/
def TransitionData.toPublic (π : TransitionParams) (data : TransitionData) :
    TransitionPublic π where
  N := data.N
  monomials I := canonicalPair data.N (data.monomials.getD ((dictionaryList π).idxOf I) (1, 1))

/-- Evaluate a linear combination of monomial plaintexts, reducing the exponents modulo `N`. -/
def evalMonomials {π : TransitionParams} (pub : TransitionPublic π)
    (coeff : Finset (Var π) → ℤ) : Pair :=
  let product (component : Pair → ℕ) :=
    (∏ I ∈ dictionary π,
      (component (pub.monomials I) : ZMod (pub.N ^ 2)) ^ LevelledHE.res (coeff I) pub.N).val
  (product Prod.fst, product Prod.snd)

/-- Raise the singleton table entry to `⌊N/2⌋`, without drawing any coins. -/
def derivedBit {π : TransitionParams} (pub : TransitionPublic π) (i : Var π) : Pair :=
  pairPow pub.N (pub.monomials {i}) ((pub.N / 2 : ℕ) : ℤ)

/-- Draw an encryption with the range sampler for the randomizer. -/
def drawPair (t N g h : ℕ) (μ : ℤ) : DrawComp Pair :=
  encryptPair N g h μ <$> drawRange t (N ^ 2)

/-- Encrypt the source monomials in public order, with a fresh randomizer for every row. -/
def sampleTable {m : Type → Type} [Monad m] (π : TransitionParams)
    (N g h x : ℕ) (randomizer : m ℕ) : m (List Pair) :=
  (dictionaryList π).mapM fun I => encryptPair N g h (monomialValue x I) <$> randomizer

/-- Draw the transition table with the scheme's range sampler. -/
def drawTransition (π : TransitionParams) (N g h x : ℕ) : DrawComp TransitionData := do
  let entries ← sampleTable π N g h x (drawRange π.t (N ^ 2))
  pure ⟨N, entries⟩

/-- The public read bases `b₀ = [c₂^Q]` and `bᵢ₊₁ = [c₁^(-Q·2^i)]`. -/
def readBase (π : TransitionParams) (N : ℕ) (c : Pair) : Fin (π.ell + 1) → ℕ :=
  Fin.cases (((c.2 : ZMod (N ^ 2)) ^ π.Q).val)
    (fun i => LevelledHE.squarings N ((inverseResidue N c.1 : ZMod (N ^ 2)) ^ π.Q) i.val)

/-- The selected product of representatives, always including the constant factor. -/
def representativeProduct (π : TransitionParams) (N : ℕ) (c : Pair) (z : Var π → Bool) : ℕ :=
  let R (j : Fin (π.ell + 1)) := LevelledHE.representative π.P N (readBase π N c j)
  R 0 * ∏ i : Var π, if z i then R i.succ else 1

/-- `def:se-checksum`, short-exponent write-up s6_read.tex at a7d4e8d8.
The checksum coefficients are discrete logarithms of the public representatives modulo `P`. -/
def checksumWeights (π : TransitionParams) (N : ℕ) (c : Pair) (P : ℕ)
    (j : Fin (π.ell + 1)) : ℕ :=
  LevelledHE.Lib.TransitionAlt.dlogNat P (LevelledHE.representative π.P N (readBase π N c j))

/-- The integer affine checksum, including the constant coefficient. -/
def checksum (π : TransitionParams) (N : ℕ) (c : Pair) (P : ℕ) (z : Var π → Bool) : ℕ :=
  let weights := checksumWeights π N c P
  weights 0 + ∑ i : Var π, if z i then weights i.succ else 0

/-- A CRT table entry, instantiated with the product of the first prime list. -/
def tab (π : TransitionParams) (N P s : ℕ) : ℕ :=
  LevelledHE.Lib.TransitionAlt.tabNat π.Q N P s

/-- There is one lift coin in `[0,r)` for each possible active term. The dummy range at zero
keeps the type inhabited for arbitrary parameters. -/
abbrev ReadCoins (π : TransitionParams) (r : ℕ) : Type := Var π → Fin (max r 1)

/-- `def:se-lifted-read`, short-exponent write-up s6_read.tex at a7d4e8d8.
The affine read includes the centred residue of the checksum constant and one lift of the
corresponding coefficient for each exponent bit. -/
noncomputable def liftedRead {π : TransitionParams} (r : ℕ) (weights : Fin (π.ell + 1) → ℕ)
    (coins : ReadCoins π r) : MvPolynomial (Var π) ℤ :=
  C (weights 0 : ZMod r).valMinAbs +
    ∑ i : Var π, C (LevelledHE.liftCoeff r (weights i.succ % r) (coins i).val) * X i

/-- Evaluate the affine read using its coefficients directly. -/
def liftedValue {π : TransitionParams} (r : ℕ) (weights : Fin (π.ell + 1) → ℕ)
    (coins : ReadCoins π r) (z : Var π → Bool) : ℤ :=
  (weights 0 : ZMod r).valMinAbs +
    ∑ i : Var π, if z i then LevelledHE.liftCoeff r (weights i.succ % r) (coins i).val else 0

/-- The interval event at the bits of the source exponent. -/
def IntervalEvent {π : TransitionParams} (x r : ℕ) (Y : MvPolynomial (Var π) ℤ) : Prop :=
  |LevelledHE.boolEval (truePoint x) Y| ≤ (π.W r : ℤ)

/-- Draw the coins for one lift, in exponent-bit order. -/
def drawReadCoins (π : TransitionParams) (r : ℕ) : DrawComp (ReadCoins π r) := do
  let vals ← (List.range π.ell).mapM fun _ => drawRange π.t r
  pure fun i => ⟨(vals.getD i.val 0) % max r 1, Nat.mod_lt _ (lt_max_of_lt_right Nat.one_pos)⟩

/-- `def:se-residue-poly`, short-exponent write-up s6_read.tex at a7d4e8d8.
The multilinearisation of the Part I Newton interpolation formula composed with a lifted read. -/
noncomputable def residuePoly (π : TransitionParams) (r j : ℕ)
    (Y : MvPolynomial (Var π) ℤ) : MvPolynomial (Var π) ℤ :=
  LevelledHE.multilinearOf fun z => LevelledHE.residueValue r j (π.W r) (LevelledHE.boolEval z Y)

/-- An independent block of lift coins for each pair of primes. -/
abbrev DecCoins (π : TransitionParams) : Type := (P : π.P) → (r : π.R) → ReadCoins π r

/-- The all-zero coin tape, used in slots that need no read. -/
def zeroDecCoins (π : TransitionParams) : DecCoins π :=
  fun _ _ _ => ⟨0, lt_max_of_lt_right Nat.one_pos⟩

/-- Coin requests indexed by first prime, second prime and bit position, in increasing order. -/
def decCoinKeys (π : TransitionParams) : List (ℕ × ℕ × ℕ) :=
  (π.P.sort (· ≤ ·)).flatMap fun P =>
    (π.R.sort (· ≤ ·)).flatMap fun r => (List.range π.ell).map fun i => (P, r, i)

/-- Interpret a list of given coins in the order of the requests. -/
def decCoinsOf (π : TransitionParams) (values : List ℕ) : DecCoins π :=
  fun P r i =>
    ⟨(values.getD ((decCoinKeys π).idxOf (P.val, r.val, i.val)) 0) % max r.val 1,
      Nat.mod_lt _ (lt_max_of_lt_right Nat.one_pos)⟩

/-- Sample each lift coin with its own range request. -/
def drawDecCoins (π : TransitionParams) : DrawComp (DecCoins π) := do
  let values ← (decCoinKeys π).mapM fun k => drawRange π.t k.2.1
  pure (decCoinsOf π values)

/-- The `(P,r)` lift for this pair and coin tape. -/
noncomputable def decRead {π : TransitionParams} (pub : TransitionPublic π) (c : Pair)
    (P : π.P) (r : π.R) (coins : DecCoins π) : MvPolynomial (Var π) ℤ :=
  liftedRead r (checksumWeights π pub.N c P) (coins P r)

/-- `def:se-decpoly`, short-exponent write-up s6_read.tex at a7d4e8d8.
The value of the decryption polynomial at one Boolean point, using the same draw for each
`(P,r)` regardless of the candidate checksum. -/
noncomputable def decPolyValue {π : TransitionParams} (pub : TransitionPublic π) (c : Pair)
    (coins : DecCoins π) (z : Var π → Bool) : ℤ :=
  (∑ P : π.P,
    let weights := checksumWeights π pub.N c P
    let read (r : π.R) := liftedValue r weights (coins P r) z
    ∑ s ∈ Finset.range (π.T + 1), (tab π pub.N P s : ℤ) *
      ∏ r : π.R, LevelledHE.residueValue r (s % r) (π.W r) (read r)) -
    inverseResidue pub.N π.Q

/-- The decryption polynomial obtained by multilinearising its Boolean-cube function. -/
noncomputable def decPoly {π : TransitionParams} (pub : TransitionPublic π) (c : Pair)
    (coins : DecCoins π) : MvPolynomial (Var π) ℤ :=
  LevelledHE.multilinearOf (decPolyValue pub c coins)

end LevelledHE.SE

end
