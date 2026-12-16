module

public import LevelledHE.Defs.Params
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.NthRoot.Defs

/-! # Parameters and parameter tests of Part II -/

@[expose] public section

namespace LevelledHE.P2

/-- A template as in `def:p2-params`, paper-v2 p2_setup.tex at f625dadd, on the paper's domain
`0 < δ < 1` and `0 < εL`. -/
def IsTemplate (δ α : ℚ) (εL : ℝ) : Prop :=
  2 ≤ α * δ ∧ 1 < (α : ℝ) * εL

/-- The input to the parameter functions of `def:p2-params`. The public depth `L` affects only
`Params.nuL`. -/
structure Params where
  δ : ℚ
  α : ℚ
  lam : ℕ

/-- Parameters at noise exponent `δ`, dimension exponent `α` and security parameter `lam`. -/
def params (δ α : ℚ) (lam : ℕ) : Params := ⟨δ, α, lam⟩

/-- `⌈δ log₂ n⌉` for rational `δ = a/b` on the paper's domain. The least `k` with
`2^(bk) ≥ n^a` is the ceiling of `Nat.clog 2 (n^a) / b`. -/
def binaryNoiseBits (δ : ℚ) (n : ℕ) : ℕ :=
  Nat.clog 2 (n ^ δ.num.toNat) ⌈/⌉ δ.den

/-- The monomials of degree at most `g` in `n` Boolean variables. -/
def monomialDictionary (n g : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.range (min g n + 1)).biUnion fun j => (Finset.univ : Finset (Fin n)).powersetCard j

/-- The public dictionary order, by size and then lexicographically by increasing indices. -/
def monomialDictionaryList (n g : ℕ) : List (Finset (Fin n)) :=
  letI order : LinearOrder (Finset (Fin n)) := LinearOrder.lift'
    (fun I => (toLex (I.card, I.sort) : ℕ ×ₗ List (Fin n))) (by
      intro I K h
      simpa using congrArg (fun u : ℕ ×ₗ List (Fin n) => (ofLex u).2.toFinset) h)
  (monomialDictionary n g).sort fun I K => order.le I K

namespace Params

variable (p : Params)

/-- `v = ⌈log₂(λ+2)⌉`. -/
def v : ℕ := logLam p.lam

/-- `n = ⌈v^α⌉`. For rational `α = a/b`, round the `b`-th root of `v^a` upward. -/
def n : ℕ :=
  let power := p.v ^ p.α.num.toNat
  let root := Nat.nthRoot p.α.den power
  if root ^ p.α.den < power then root + 1 else root

/-- The number of fair bits whose product has the row noise law. -/
def noiseBits : ℕ := binaryNoiseBits p.δ p.n

/-- The dyadic noise rate `η`. -/
noncomputable def eta : ℝ := 1 / 2 ^ p.noiseBits

/-- `κ = ⌈v^3 / (2^45 ⌈log₂(n+1)⌉²)⌉`, using the division formula for a positive numerator. -/
def kappa : ℕ := (p.v ^ 3 - 1) / (2 ^ 45 * Nat.clog 2 (p.n + 1) ^ 2) + 1

/-- The bit length always indexes a description in an admissible family. -/
theorem kappa_pos : 0 < p.kappa := Nat.zero_lt_succ _

/-- The digit width `w = ⌈v/2⌉`. -/
def w : ℕ := p.v ⌈/⌉ 2

/-- The number of digits `d = ⌈κ/w⌉`. -/
def d : ℕ := p.kappa ⌈/⌉ p.w

/-- The least `k` with `2^(2k) ≥ 2^24 d`, so `2^k ≥ 4096√d`. -/
def qBits : ℕ := Nat.clog 2 (2 ^ 24 * p.d) ⌈/⌉ 2

/-- The angle grid `q`. -/
def q : ℕ := 2 ^ p.qBits

instance : NeZero p.q := ⟨(Nat.pow_pos (by decide)).ne'⟩

/-- The number `c` of replicas in each angle-table cell, rounded up to a power of two. -/
def c : ℕ := 2 ^ Nat.clog 2 (2 ^ 20 * p.d ^ 2 * (p.v ^ 2 + 1))

/-- The degree bound `g = 201q`. -/
def g : ℕ := 201 * p.q

/-- The dictionary of subsets of `[n]` of size at most `g`. -/
def dictionary : Finset (Finset (Fin p.n)) := monomialDictionary p.n p.g

/-- The dictionary at the scheme parameters, in its public order. -/
def dictionaryList : List (Finset (Fin p.n)) := monomialDictionaryList p.n p.g

/-- The dictionary size `J`, computed from binomial coefficients for the parameter tests. -/
def J : ℕ := ∑ j ∈ Finset.range (min p.g p.n + 1), p.n.choose j

/-- The angle table contains `d·2^w c` records of `log₂ q` binary rows each. -/
def tableRecords : ℕ := p.d * 2 ^ p.w * p.c

/-- The number of binary LPN rows under one key in one angle table. -/
def tableRows : ℕ := p.tableRecords * p.qBits

/-- The window half-width for phase sampling. -/
noncomputable def window : ℝ := 1 / (10 ^ 4 * p.J)

/-- The attempt cap for one phase sampling. -/
def phaseCap : ℕ := 10 ^ 4 * p.J * p.v ^ 2

/-- The precision for the three operation implementations is `v^2`. -/
def implementationPrecision : ℕ := p.v ^ 2

/-- Each implemented quantum operation has error at most `2^(-v^2)`. -/
noncomputable def implementationError : ℝ := 1 / 2 ^ p.implementationPrecision

/-- The precision parameter of `Act` and the attempt cap of the group sampler. -/
def actPrecision : ℕ := 2 * p.v ^ 2

/-- The internal lane count at depth bound `L`. -/
def nuL (L : ℕ) : ℕ := 2 ^ Nat.clog 2 (2 ^ 12 * (L + p.v ^ 2 + 1))

/-- The delivered lane count. -/
def nu : ℕ := 2 ^ Nat.clog 2 (2 ^ 12 * (p.v ^ 2 + 1))

end Params

/-- `def:p2-setup-tests`, paper-v2 p2_setup.tex at f625dadd. Parameter tests of Part II.
The last clause is the integer form of `200 d η log₂ q ≤ 1`, after multiplying by `2^noiseBits`. -/
def SetupTests (p : Params) : Prop :=
  8 ≤ p.v ∧ p.J ≤ 2 ^ p.v ∧ 10 ^ 4 * p.J ≤ 2 ^ (p.kappa - 1) ∧
    200 * p.d * p.qBits ≤ 2 ^ p.noiseBits

instance (p : Params) : Decidable (SetupTests p) := by
  unfold SetupTests
  infer_instance

end LevelledHE.P2

end
