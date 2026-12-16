module

public import LevelledHE.Defs.Paillier
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Binomial
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Transition keys, lifted reads and the decryption polynomial

`def:transition-params`, `lem:rep` and `lem:checksum` are from paper-v2 p1_setup.tex at f8b6d4a6.
`def:dictionary`, `def:transition-key` and `def:decryption-poly` are from paper-v2 p1_read.tex at
f8b6d4a6.

**Representation choices** (declared in `CORRESPONDENCE.md`):
- An indicator variable `z_{r,j,a}` is a triple `(r, j, a)` with `r ∈ ℛ`, `j < d_r` (the paper's
  `1 ≤ j ≤ d_r`, zero-based) and `1 ≤ a < r` (the non-zero elements of `𝔽_r`).
- Polynomials in the indicator variables are `MvPolynomial (Var π) ℤ` (or `ℚ`); their value at a
  point `z ∈ {0,1}^V` is `boolEval z`.
- "The multilinear polynomial of a function `F` on `{0,1}^V`" is `multilinearOf F`, defined by the
  paper's Möbius formula `F̂(I) = Σ_{I' ⊆ I} (-1)^{|I∖I'|} F(1_{I'})`.
- Ciphertexts of the transition key (the units `Enc_{N'}(z_I)`) are stored as natural numbers and
  read in `ZMod (N'^2)`.
- The coins of a lifted read at `r` are one element of `{0, …, r-1}` for every indicator variable
  (only those of `r` are used): the paper's "a uniform element of `{0,…,r-1}` for each pair
  `(j, a)`".
-/

@[expose] public section

namespace LevelledHE

open MvPolynomial
open scoped Matrix

/-! ### Admissible parameters (`def:transition-params`) -/

/-- `def:transition-params` (paper-v2 p1_setup.tex at f8b6d4a6). The integers `t`, `K_*` and `T`, the
set `𝒫` of CRT primes with product `Q`, the set `ℛ` of odd primes, and the integers `d_r`, `W_r`
and `w_r` for each `r ∈ ℛ`. The last three are functions on `ℕ` read only on `ℛ`. -/
structure TransitionParams where
  /-- The prime length `t` of the moduli. -/
  t : ℕ
  /-- The bound `K_*` on the CRT primes. -/
  Kstar : ℕ
  /-- The checksum bound `T`. -/
  T : ℕ
  /-- The weight cap `w_r` of the mask at `r`. -/
  w : ℕ → ℕ
  /-- The set `𝒫` of CRT primes. -/
  P : Finset ℕ
  /-- The set `ℛ` of small odd primes. -/
  R : Finset ℕ
  /-- The mask width `d_r`. -/
  d : ℕ → ℕ
  /-- The half-width `W_r` of the reads at `r`. -/
  W : ℕ → ℕ

namespace TransitionParams

variable (π : TransitionParams)

/-- `K = |𝒫|`. -/
def K : ℕ := π.P.card

/-- `Q`, the product of the primes of `𝒫`. -/
def Q : ℕ := ∏ P ∈ π.P, P

/-- The degree cap `g_r = min(4W_r, w_r, d_r)` on dictionary terms at field `r`. -/
def g (r : ℕ) : ℕ := min (4 * π.W r) (min (π.w r) (π.d r))

/-- The strict lower bound on `Q` of `def:transition-params`, with the ceiling binary logarithm. -/
def crtProductBound (t Kstar : ℕ) : ℕ := 2 ^ (4 * t * (4 * t + Nat.clog 2 (Kstar + 1)))

/-- `def:transition-params` (paper-v2 p1_setup.tex at f8b6d4a6). The constraints on the minimum and
maximum of the nonempty set `𝒫` are expressed pointwise. -/
structure Admissible : Prop where
  /-- `𝒫` is nonempty. -/
  nonempty_P : π.P.Nonempty
  /-- `𝒫` is a set of primes. -/
  prime_P : ∀ P ∈ π.P, P.Prime
  /-- `ℛ` is a set of odd primes. -/
  oddPrime_R : ∀ r ∈ π.R, r.Prime ∧ r ≠ 2
  /-- (a) `t ≥ 64`. -/
  t_ge : 64 ≤ π.t
  /-- `K < min 𝒫`. -/
  K_lt_P : ∀ P ∈ π.P, π.K < P
  /-- `max 𝒫 ≤ K_*`. -/
  le_Kstar : ∀ P ∈ π.P, P ≤ π.Kstar
  /-- (b) `K_* < 2^(t-1)`. -/
  Kstar_lt : π.Kstar < 2 ^ (π.t - 1)
  /-- `Q > 2^(4t(4t + ⌈log₂(K_*+1)⌉))`. -/
  Q_gt : crtProductBound π.t π.Kstar < π.Q
  /-- `T ≥ 4t(max 𝒫 - 2)`. -/
  T_ge : ∀ P ∈ π.P, 4 * π.t * (P - 2) ≤ π.T
  /-- (c) `∏_{r∈ℛ} r > T`. -/
  T_lt : π.T < ∏ r ∈ π.R, r
  /-- (d) `d_r ≥ 1`. -/
  d_pos : ∀ r ∈ π.R, 1 ≤ π.d r
  /-- `W_r ≥ (r - 1)/2`. -/
  W_ge : ∀ r ∈ π.R, (r - 1) / 2 ≤ π.W r
  /-- `w_r ≥ 1`. -/
  w_pos : ∀ r ∈ π.R, 1 ≤ π.w r

/-! ### Indicator variables -/

/-- The triples `(r, j, a)` with `r ∈ ℛ`, `j < d_r` and `0 < a < r`. -/
def varSet : Finset (ℕ × ℕ × ℕ) :=
  π.R.biUnion fun r =>
    ((Finset.range (π.d r)) ×ˢ (Finset.Ioo 0 r)).image fun ja => (r, ja.1, ja.2)

end TransitionParams

/-- **The indicator variables** `z_{r,j,a}`: `r ∈ ℛ`, `j < d_r` (the paper's `1 ≤ j ≤ d_r`,
zero-based), `a ∈ 𝔽_r ∖ {0}` as `1 ≤ a < r`. There are `V = Σ_{r∈ℛ} d_r (r-1)` of them. -/
abbrev Var (π : TransitionParams) : Type := {v : ℕ × ℕ × ℕ // v ∈ π.varSet}

theorem TransitionParams.mem_varSet {π : TransitionParams} {v : ℕ × ℕ × ℕ} :
    v ∈ π.varSet ↔ v.1 ∈ π.R ∧ v.2.1 < π.d v.1 ∧ 0 < v.2.2 ∧ v.2.2 < v.1 := by
  obtain ⟨r, j, a⟩ := v
  simp only [TransitionParams.varSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Finset.mem_Ioo, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨r', hr', j', a', ⟨hj', ha'⟩, rfl, rfl, rfl⟩
    exact ⟨hr', hj', ha'⟩
  · rintro ⟨hr, hj, ha⟩
    exact ⟨r, hr, j, a, ⟨hj, ha⟩, rfl, rfl, rfl⟩

namespace Var

variable {π : TransitionParams}

/-- The prime `r` of `z_{r,j,a}`. -/
def r (v : Var π) : ℕ := v.1.1

/-- The coordinate `j` of `z_{r,j,a}` (zero-based). -/
def j (v : Var π) : ℕ := v.1.2.1

/-- The non-zero element `a` of `𝔽_r` of `z_{r,j,a}`, as `1 ≤ a < r`. -/
def a (v : Var π) : ℕ := v.1.2.2

theorem j_lt (v : Var π) : v.j < π.d v.r := (TransitionParams.mem_varSet.mp v.2).2.1

/-- The coordinate `j` as an index into `𝔽_r^{d_r}`. -/
def jFin (v : Var π) : Fin (π.d v.r) := ⟨v.j, v.j_lt⟩

end Var

/-- The number `V` of indicator variables. -/
def numVars (π : TransitionParams) : ℕ := Fintype.card (Var π)

/-- `def:dictionary` (paper-v2 p1_read.tex at f8b6d4a6). A set of indices belongs to the dictionary when it uses at
most `g_r` indices from each field `r` and every pair `(r,j)` occurs at most once. The latter
condition says that projection onto the pairs preserves the cardinality. -/
def dictionary (π : TransitionParams) : Finset (Finset (Var π)) :=
  Finset.univ.filter fun I =>
    (∀ r ∈ π.R, (I.filter fun v => v.r = r).card ≤ π.g r) ∧
    (I.image fun v => (v.r, v.j)).card = I.card

/-- The public order of `def:dictionary`. Sort by size, then lexicographically as lists
of triples `(r,j,a)` in ascending order. -/
def dictionaryList (π : TransitionParams) : List (Finset (Var π)) :=
  letI varOrder : LinearOrder (Var π) := LinearOrder.lift'
    (fun v => (toLex (v.r, toLex (v.j, v.a)) : ℕ ×ₗ (ℕ ×ₗ ℕ)))
    (fun _ _ h => Subtype.ext h)
  letI : LE (Var π) := varOrder.toLE
  letI setOrder : LinearOrder (Finset (Var π)) := LinearOrder.lift'
    (fun I => (toLex (I.card, I.sort) : ℕ ×ₗ List (Var π))) (by
      intro I J h
      simpa using congrArg (fun p : ℕ ×ₗ List (Var π) => (ofLex p).2.toFinset) h)
  letI : LE (Finset (Var π)) := setOrder.toLE
  (dictionary π).sort fun a b => setOrder.le a b

/-- `J = |𝓘|`, the number of encrypted monomials in `def:dictionary`. -/
def numMonomials (π : TransitionParams) : ℕ := (dictionary π).card

/-! ### Masks, the true point and multilinear polynomials -/

/-- A **mask** `𝐟 = (𝐟_r)_{r∈ℛ}` with `𝐟_r ∈ 𝔽_r^{d_r}` (given for every `r`, read on `ℛ`). -/
abbrev Mask (π : TransitionParams) : Type := (r : ℕ) → Fin (π.d r) → ZMod r

/-- The weight `wt(𝐟_r)`: the number of non-zero coordinates. -/
def weight {k r : ℕ} (f : Fin k → ZMod r) : ℕ := (Finset.univ.filter fun j => f j ≠ 0).card

/-- A mask is admissible when its weight in each field `r` is at most `w_r`. -/
def Mask.Admissible {π : TransitionParams} (f : Mask π) : Prop :=
  ∀ r ∈ π.R, weight (f r) ≤ π.w r

/-- **The true point** `𝐳(𝐟) ∈ {0,1}^V`: `z_{r,j,a}(𝐟) = [f_{r,j} = a]`. -/
def truePoint {π : TransitionParams} (f : Mask π) (v : Var π) : Bool :=
  decide (f v.r v.jFin = (v.a : ZMod v.r))

/-- The value of a polynomial in the indicator variables at a point `z ∈ {0,1}^V`. -/
noncomputable def boolEval {σ R : Type*} [CommSemiring R] (z : σ → Bool) (p : MvPolynomial σ R) :
    R :=
  eval (fun v => if z v then 1 else 0) p

/-- The point `𝟏_{I}` with ones exactly on `I`. -/
def indicatorPoint {σ : Type*} [DecidableEq σ] (I : Finset σ) (v : σ) : Bool := decide (v ∈ I)

/-- The monomial `z_I`, the product of the variables of `I`. -/
noncomputable def monomialOf {σ R : Type*} [CommSemiring R] (I : Finset σ) : MvPolynomial σ R :=
  ∏ v ∈ I, X v

/-- **The Möbius coefficient** `F̂(I) = Σ_{I' ⊆ I} (-1)^{|I∖I'|} F(𝟏_{I'})` of a function on
`{0,1}^σ`. It reads `F` only at the points `𝟏_{I'}`, `I' ⊆ I` (every bit outside `I` zero), so it is
the coefficient of `z_I` in the multilinear polynomial of the restriction of `F` to `{0,1}^I` (bits
outside `I` set to `0`); for a finite `σ` it is the coefficient of `z_I` in the multilinear
polynomial of `F` itself (`multilinearOf`). For an infinite `σ`, `F` need not have a multilinear
polynomial at all (the OR of all coordinates of `{0,1}^ℕ` has none). -/
def mobiusCoeff {σ R : Type*} [DecidableEq σ] [CommRing R] (F : (σ → Bool) → R) (I : Finset σ) :
    R :=
  ∑ I' ∈ I.powerset, (-1 : R) ^ (I \ I').card * F (indicatorPoint I')

/-- For finite `σ` the multilinear polynomial of `F` on `{0,1}^σ` is `Σ_I F̂(I) z_I`, by
the Möbius formula (paper-v2 p1_read.tex at f8b6d4a6). It is multilinear
(square-free) by construction, a combination of the square-free monomials `monomialOf I`; the type
`MvPolynomial σ R` alone would also allow `X_v^2`. -/
noncomputable def multilinearOf {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (F : (σ → Bool) → R) : MvPolynomial σ R :=
  ∑ I : Finset σ, C (mobiusCoeff F I) * monomialOf I

/-- The Möbius expansion of a function on the indicator cube, retaining just dictionary terms
(`lem:poly`). -/
noncomputable def dictionaryPoly (π : TransitionParams) {R : Type*} [CommRing R]
    (F : (Var π → Bool) → R) : MvPolynomial (Var π) R :=
  ∑ I ∈ dictionary π, C (mobiusCoeff F I) * monomialOf I

/-- The degree of a polynomial in field `r`. For each monomial sum only the
exponents of the indicators over `r`, and take the maximum of these sums. -/
def fieldDegree {π : TransitionParams} {R : Type*} [CommSemiring R]
    (F : MvPolynomial (Var π) R) (r : ℕ) : ℕ :=
  F.support.sup fun m => m.sum fun v e => if v.r = r then e else 0

/-! ### Transition keys (`def:transition-key`) -/

/-- The bits `𝐱 ∈ {0,1}^{4t}` of `D^{(Q)}_N`: `D^{(Q)}_N = Σ_{i<4t} x_i 2^i`
(`lem:paillier`(c) gives `D^{(Q)}_N < 2^{4t}`). -/
def exponentBits (π : TransitionParams) (N : ℕ) (i : Fin (4 * π.t)) : Bool :=
  (decExp N π.Q).testBit i

/-- `def:transition-key` (paper-v2 p1_read.tex at f8b6d4a6). The public part includes the two moduli,
for each `r` a
matrix `𝐀_r ∈ 𝔽_r^{4t × d_r}` and the masked exponent `𝐲_r ∈ 𝔽_r^{4t}`, with the residues
`Enc_{N'}(z_I)` modulo `N'²` at the entries `I` of the dictionary. -/
structure TransitionPublic (π : TransitionParams) where
  /-- The modulus `N` the key leaves. -/
  N : ℕ
  /-- The modulus `N'` the key enters (`N' = N` is allowed). -/
  N' : ℕ
  /-- The matrices `𝐀_r`. -/
  A : (r : ℕ) → Matrix (Fin (4 * π.t)) (Fin (π.d r)) (ZMod r)
  /-- The masked exponents `𝐲_r`. -/
  y : (r : ℕ) → Fin (4 * π.t) → ZMod r
  /-- The units `Enc_{N'}(z_I)`, as residues modulo `N'²`. -/
  monomials : Finset (Var π) → ℕ

/-- **A transition key** (`def:transition-key`): its public part and its secret mask. -/
structure TransitionKey (π : TransitionParams) where
  /-- The public part. -/
  pub : TransitionPublic π
  /-- The mask `𝐟`, secret. -/
  mask : Mask π

/-- **A transition key from `N` to `N'` with mask `𝐟`** (`def:transition-key`): `N` and `N'` are
moduli for `t`; `wt(𝐟_r) ≤ w_r`; `𝐲_r = 𝐀_r 𝐟_r + 𝐱` with the bits `𝐱` of `D^{(Q)}_N` read in `𝔽_r`;
and for every index set `I` in the dictionary, `Enc_{N'}(z_I)` is a unit of `ℤ_{N'²}^*`
whose plaintext is `z_I(𝐟)`. "Every fixed transition key" means every key with this property. -/
structure TransitionKey.Valid {π : TransitionParams} (key : TransitionKey π) : Prop where
  /-- `N` is a modulus. -/
  modulus : IsModulus π.t key.pub.N
  /-- `N'` is a modulus. -/
  modulus' : IsModulus π.t key.pub.N'
  /-- `wt(𝐟_r) ≤ w_r` for every `r ∈ ℛ`. -/
  weight_le : key.mask.Admissible
  /-- `𝐲_r = 𝐀_r 𝐟_r + 𝐱` in `𝔽_r^{4t}`. -/
  masked : ∀ r ∈ π.R, key.pub.y r =
    key.pub.A r *ᵥ key.mask r + fun i => if exponentBits π key.pub.N i then 1 else 0
  /-- `Enc_{N'}(z_I)` is a unit for every `I` in the dictionary. -/
  monomial_unit : ∀ I : Finset (Var π), I ∈ dictionary π →
    IsUnit ((key.pub.monomials I : ℕ) : ZMod (key.pub.N' ^ 2))
  /-- Its plaintext is `z_I(𝐟)`. -/
  monomial_plaintext : ∀ I : Finset (Var π), I ∈ dictionary π →
    plaintext key.pub.N' (key.pub.monomials I) = if ∀ v ∈ I, truePoint key.mask v then 1 else 0

/-- Evaluate an integer linear combination of the encrypted dictionary monomials using Paillier
homomorphism. Exponents are reduced modulo the target modulus (`def:slot`, `lem:derived-bits`). -/
def evalMonomials {π : TransitionParams} (pub : TransitionPublic π)
    (coeff : Finset (Var π) → ℤ) : ℕ :=
  (∏ I ∈ dictionary π,
    ((pub.monomials I : ℕ) : ZMod (pub.N' ^ 2)) ^ res (coeff I) pub.N').val

/-! ### Lifted reads and residue polynomials ("Reads and their residues") -/

/-- `NeZero (max r 1)`, so that `{0, …, r-1}` (as `Fin (max r 1)`) is a nonempty finite type. -/
instance (r : ℕ) : NeZero (max r 1) := ⟨by omega⟩

/-- **The coins of one lifted read at `r`**: an element of `{0, …, r-1}` for every indicator
variable (as `Fin (max r 1)`, which is `Fin r` for `r ≥ 1`); the read at `r` uses those of the
variables `z_{r,j,a}`. Under the uniform law they are independent and uniform. -/
abbrev ReadCoins (π : TransitionParams) (r : ℕ) : Type := Var π → Fin (max r 1)

/-- `κ_{j,a} = [-a (𝐀_r^⊤ 𝛚)_j]_r` for the variable `z_{r,j,a}` (`lem:masked-read`). -/
def kappa {π : TransitionParams} (pub : TransitionPublic π) (r : ℕ) (ω : Fin (4 * π.t) → ZMod r)
    (v : Var π) (h : v.r = r) : ℕ :=
  (-(v.a : ZMod r) * ((pub.A r)ᵀ *ᵥ ω) (h ▸ v.jFin)).val

/-- The lifted coefficient `κ̃`: `κ - r` if the coin `u < κ` (probability `κ/r` for a uniform `u`),
and `κ` otherwise. -/
def liftCoeff (r κ u : ℕ) : ℤ := if u < κ then (κ : ℤ) - r else κ

/-- **The lifted read** of `𝛚 ∈ 𝔽_r^{4t}` at `r`, for the coins `u`: the integer affine form
`Y = [𝛚^⊤ 𝐲_r]ᶜᵉⁿ_r + Σ_{j,a} κ̃_{j,a} z_{r,j,a}` in the indicator variables of `r`.
For the odd primes `r`, `ZMod.valMinAbs` takes its values in `[-(r-1)/2, (r-1)/2]`. -/
noncomputable def liftedRead {π : TransitionParams} (pub : TransitionPublic π) (r : ℕ)
    (ω : Fin (4 * π.t) → ZMod r) (u : ReadCoins π r) : MvPolynomial (Var π) ℤ :=
  C (ω ⬝ᵥ pub.y r).valMinAbs +
    ∑ v : Var π, if h : v.r = r then C (liftCoeff r (kappa pub r ω v h) (u v)) * X v else 0

/-- **The interval event** of a lifted read `Y` at `r`, for the key's mask: `|Y(𝐳(𝐟))| ≤ W_r`. -/
def IntervalEvent {π : TransitionParams} (key : TransitionKey π) (r : ℕ)
    (Y : MvPolynomial (Var π) ℤ) : Prop :=
  |boolEval (truePoint key.mask) Y| ≤ (π.W r : ℤ)

/-- The bound on a lifted read's interval failure probability at `r` (`lem:interval-failure`). -/
noncomputable def readFailureBound (π : TransitionParams) (r : ℕ) : ℝ :=
  2 * Real.exp (-2 * ((π.W r : ℝ) - ((r : ℝ) - 1) / 2) ^ 2 / ((π.w r : ℝ) * (r : ℝ) ^ 2))

/-- The coefficient `Σ_{i'=0}^{i} (-1)^{i-i'} C(i, i') [i' - W ≡ s (mod r)]` of Newton's formula. -/
def newtonCoeff (r s W i : ℕ) : ℤ :=
  ∑ i' ∈ Finset.range (i + 1),
    (-1 : ℤ) ^ (i - i') * (i.choose i' : ℤ) * (if (i' : ℤ) - W ≡ (s : ℤ) [ZMOD (r : ℤ)] then 1 else 0)

/-- `β_{r,s}` on integers (`lem:residue-poly`), given by
`β_{r,s}(Y) = Σ_{i=0}^{2W_r} (Σ_{i'≤i} (-1)^{i-i'} C(i,i') [i'-W_r ≡ s]) · C(Y + W_r, i)`, with the
binomial coefficient of an integer (`Ring.choose`, `v(v-1)⋯(v-i+1)/i!`). -/
def residueValue (r s W : ℕ) (v : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (2 * W + 1), newtonCoeff r s W i * Ring.choose (v + W) i

/-- **The residue polynomial** `β_{r,s}(Y)` of a lifted read `Y` at `r`: the multilinear polynomial
that agrees with `β_{r,s}(Y(𝐳))` at every `𝐳 ∈ {0,1}^V`, with `W = W_r`. -/
noncomputable def residuePoly (π : TransitionParams) (r s : ℕ) (Y : MvPolynomial (Var π) ℤ) :
    MvPolynomial (Var π) ℤ :=
  multilinearOf fun z => residueValue r s (π.W r) (boolEval z Y)

/-! ### Computations that make lifted reads with fresh coins (`lem:interval-failure`) -/

/-- The coins of one round: coins for a lifted read at every `r ∈ ℛ` (a read at `r` uses those of
`r`). -/
abbrev RoundCoins (π : TransitionParams) : Type := (r : π.R) → ReadCoins π r

/-- **A computation that makes `q` lifted reads with fresh coins, at fixed transition keys indexed
by `ι`** (`lem:interval-failure`): before its `k`-th read it chooses the key `i ∈ ι`, the prime
`r ∈ ℛ` and the vector `𝛚` as a function of the coins of its earlier reads (the strict prefix
`u 0, …, u (k-1)` of the tape, `query`); the `k`-th read then uses the fresh coins `u k` of round
`k` (`read`), at the chosen prime's block. (A computation that also uses randomness of its own is a
mixture of these, and one that makes fewer reads is one of these with reads added.) -/
structure ReadStrategy (π : TransitionParams) (ι : Type) (q : ℕ) where
  /-- The key, prime and vector of the `k`-th read, from the coins of the earlier reads. -/
  next : (k : Fin q) → (Fin k → RoundCoins π) → ι × (r : π.R) × (Fin (4 * π.t) → ZMod r)

/-- The key, prime and vector of the `k`-th read of a strategy, given all coins. -/
def ReadStrategy.query {π : TransitionParams} {ι : Type} {q : ℕ} (S : ReadStrategy π ι q)
    (u : Fin q → RoundCoins π) (k : Fin q) : ι × (r : π.R) × (Fin (4 * π.t) → ZMod r) :=
  S.next k fun j => u ⟨j, lt_trans j.2 k.2⟩

/-- The `k`-th lifted read of a strategy, given the keys and all coins: at the chosen key, prime and
vector, with the fresh coins of round `k`. -/
noncomputable def ReadStrategy.read {π : TransitionParams} {ι : Type} {q : ℕ}
    (S : ReadStrategy π ι q) (keys : ι → TransitionPublic π) (u : Fin q → RoundCoins π)
    (k : Fin q) : MvPolynomial (Var π) ℤ :=
  liftedRead (keys (S.query u k).1) (S.query u k).2.1 (S.query u k).2.2 (u k (S.query u k).2.1)

/-! ### Checksums and tables ("Checksums and the Chinese remainder theorem") -/

/-- `c_i = [c^{2^i}]_{N²}`. -/
def squarings (N : ℕ) (c : ZMod (N ^ 2)) (i : ℕ) : ℕ := (c ^ (2 ^ i)).val

/-- The least offset `h ∈ {0, …, |𝒫|}` for which no `P ∈ 𝒫` divides `c + h N²`, if any,
together with the number of divisibility tests charged by testing against all `|𝒫|` primes
at every candidate examined (`lem:rep`, paper-v2 p1_setup.tex at f8b6d4a6). -/
def representativeSearch (primes : Finset ℕ) (N c : ℕ) : Option ℕ × ℕ :=
  let count := primes.card + 1
  let h := (List.range count).findIdx fun h => decide (∀ P ∈ primes, ¬ P ∣ c + h * N ^ 2)
  (if h < count then some h else none, primes.card * min (h + 1) count)

/-- The offset selected by `representativeSearch`. Its default is zero for inputs with no valid
offset, which are outside the hypotheses of `lem:rep`. -/
def representativeOffset (primes : Finset ℕ) (N c : ℕ) : ℕ :=
  (representativeSearch primes N c).1.getD 0

/-- The representative `b = c + h N²` for the chosen offset `h` (`lem:rep`). -/
def representative (primes : Finset ℕ) (N c : ℕ) : ℕ :=
  c + representativeOffset primes N c * N ^ 2

/-- The integer product `X = ∏_{i<4t} b_i ^ x_i` of the chosen representatives (`lem:rep`). -/
def representativeProduct (π : TransitionParams) (N : ℕ)
    (c : Fin (4 * π.t) → ℕ) (x : Fin (4 * π.t) → Bool) : ℕ :=
  ∏ i, if x i then representative π.P N (c i) else 1

open Classical in
/-- **The fixed generator of `𝔽_P^*`**: the least `g ∈ {1, …, P-1}` of multiplicative order `P - 1`
(the paper: "fix a generator of the cyclic group `𝔽_P^*` (say the least one)"); `1` if there is none. -/
noncomputable def leastGenerator (P : ℕ) : ℕ :=
  if h : ∃ g, 0 < g ∧ g < P ∧ orderOf (g : ZMod P) = P - 1 then Nat.find h else 1

open Classical in
/-- The discrete logarithm to the base `leastGenerator P` in `{0, …, P-2}` for an element of
`𝔽_P^*` (`lem:checksum`). The total Lean function returns zero when this logarithm does not exist. -/
noncomputable def dlog (P x : ℕ) : ℕ :=
  if h : ∃ e, e < P - 1 ∧ (leastGenerator P : ZMod P) ^ e = (x : ZMod P) ∧ ¬ P ∣ x then
    Nat.find h else 0

/-- **The checksum coefficients** `ω_{P,i} = dlog_P([b_i]_P)` of `c` at `P` (`lem:checksum`). -/
noncomputable def checksumWeights (π : TransitionParams) (N : ℕ) (c : ZMod (N ^ 2)) (P : ℕ)
    (i : Fin (4 * π.t)) : ℕ :=
  dlog P (representative π.P N (squarings N c i))

/-- **The checksum** `S_P = 𝛚_P^⊤ 𝐱`, for `𝐱 ∈ {0,1}^{4t}`. -/
noncomputable def checksum (π : TransitionParams) (N : ℕ) (c : ZMod (N ^ 2)) (P : ℕ)
    (x : Fin (4 * π.t) → Bool) : ℕ :=
  ∑ i, checksumWeights π N c P i * (if x i then 1 else 0)

/-- **The table** `tab_P(s) = [[g_P^s (Q/P)^{-1}]_P · P^{-1}]_{N²}` (`lem:checksum`), with
`(Q/P)^{-1}` an inverse modulo `P` and `P^{-1}` an inverse modulo `N²`. -/
noncomputable def tab (π : TransitionParams) (N P s : ℕ) : ℕ :=
  (((((leastGenerator P : ZMod P) ^ s) * ((π.Q / P : ℕ) : ZMod P)⁻¹).val : ZMod (N ^ 2)) *
    ((P : ZMod (N ^ 2))⁻¹)).val

/-! ### The decryption polynomial (`def:decryption-poly`) -/

/-- The coins of a decryption polynomial: independent coins for each of its `K |ℛ|` lifted reads
`Y_{P,r}`. -/
abbrev DecCoins (π : TransitionParams) : Type := (P : π.P) → (r : π.R) → ReadCoins π r

/-- The lifted read `Y_{P,r}` of a decryption polynomial: the lifted read at `r` of the reduction of
`𝛚_P` modulo `r`. -/
noncomputable def decRead {π : TransitionParams} (pub : TransitionPublic π) (c : ZMod (pub.N ^ 2))
    (P : π.P) (r : π.R) (coins : DecCoins π) : MvPolynomial (Var π) ℤ :=
  liftedRead pub r (fun i => (checksumWeights π pub.N c P i : ZMod r)) (coins P r)

/-- `β_P = Σ_{s=0}^{T} tab_P(s) ∏_{r∈ℛ} β_{r,[s]_r}(Y_{P,r})`. -/
noncomputable def betaP {π : TransitionParams} (pub : TransitionPublic π) (c : ZMod (pub.N ^ 2))
    (P : π.P) (coins : DecCoins π) : MvPolynomial (Var π) ℤ :=
  ∑ s ∈ Finset.range (π.T + 1),
    C (tab π pub.N P s : ℤ) * ∏ r : π.R, residuePoly π r (s % r) (decRead pub c P r coins)

/-- `def:decryption-poly` (paper-v2 p1_read.tex at f8b6d4a6).
`Φ_c = Σ_{P∈𝒫} β_P - [Q^{-1}]_{N²}`, a polynomial with integer coefficients in the indicator
variables, depending on `c`, the public part of the key and the coins of its reads. The products
are multilinear because each residue factor uses only the indicators of its own field. -/
noncomputable def decPoly {π : TransitionParams} (pub : TransitionPublic π) (c : ZMod (pub.N ^ 2))
    (coins : DecCoins π) : MvPolynomial (Var π) ℤ :=
  (∑ P : π.P, betaP pub c P coins) - C (((π.Q : ZMod (pub.N ^ 2))⁻¹).val : ℤ)

end LevelledHE

end
