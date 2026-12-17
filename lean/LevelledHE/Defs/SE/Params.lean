module

public import LevelledHE.Defs.G.Params
public import LevelledHE.Defs.SE.PrimeSampler
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace LevelledHE.SE

/-! The parameters and ordered setup tests of the short-exponent construction. -/

/-- The parameters shared by a transition table, its reads, and the decoder. -/
structure TransitionParams where
  t : ℕ
  ell : ℕ
  Kstar : ℕ
  T : ℕ
  P : Finset ℕ
  R : Finset ℕ
  W : ℕ → ℕ
  d : ℕ

namespace TransitionParams

variable (π : TransitionParams)

/-- The number of CRT primes. -/
def K : ℕ := π.P.card

/-- The product of the CRT primes. -/
def Q : ℕ := ∏ P ∈ π.P, P

/-- The binary logarithm `B` of the selected-product bound. -/
def crtExponent (ell t Kstar : ℕ) : ℕ :=
  (ell + 1) * (4 * t + Nat.clog 2 (Kstar + 1))

/-- The strict upper bound on a product of selected representatives. -/
def crtProductBound (ell t Kstar : ℕ) : ℕ := 2 ^ crtExponent ell t Kstar

/-- The consequences of passing setup used by the fixed-table statements. -/
structure Admissible : Prop where
  nonempty_P : π.P.Nonempty
  prime_P : ∀ P ∈ π.P, P.Prime
  oddPrime_R : ∀ r ∈ π.R, r.Prime ∧ r ≠ 2
  t_ge : 64 ≤ π.t
  ell_pos : 1 ≤ π.ell
  arity_le : π.ell + 1 ≤ 4 * π.t
  K_lt_P : ∀ P ∈ π.P, π.K < P
  le_Kstar : ∀ P ∈ π.P, P ≤ π.Kstar
  Kstar_lt : π.Kstar < 2 ^ (π.t - 1)
  Q_gt : crtProductBound π.ell π.t π.Kstar < π.Q
  T_ge : ∀ P ∈ π.P, (π.ell + 1) * (P - 2) ≤ π.T
  T_lt : π.T < ∏ r ∈ π.R, r
  d_pos : 1 ≤ π.d
  W_ge : ∀ r ∈ π.R, (r - 1) / 2 ≤ π.W r

end TransitionParams

/-- The variables are the least-significant-bit-first positions of the short exponent. -/
abbrev Var (π : TransitionParams) := Fin π.ell

/-- The degree-bounded dictionary, including the empty monomial. -/
def dictionary (π : TransitionParams) : Finset (Finset (Var π)) :=
  P2.monomialDictionary π.ell π.d

/-- The dictionary in size order, breaking ties lexicographically by increasing indices. -/
def dictionaryList (π : TransitionParams) : List (Finset (Var π)) :=
  P2.monomialDictionaryList π.ell π.d

/-- The dictionary size, computed by binomial coefficients before any table is enumerated. -/
def numMonomials (π : TransitionParams) : ℕ :=
  ∑ j ∈ Finset.range (min π.ell π.d + 1), π.ell.choose j

/-- The validity check on the modulus in a supplied key. -/
def IsKeyModulus (π : TransitionParams) (N : ℕ) : Prop :=
  Odd N ∧ Nstar π.t ≤ N ∧ N < 2 ^ (2 * π.t) ∧ Nat.Coprime N π.Q

instance (π : TransitionParams) (N : ℕ) : Decidable (IsKeyModulus π N) := by
  unfold IsKeyModulus
  infer_instance

/-- The error multiplier `B₀ = 16(K_* + 4)`. -/
def B0 (π : TransitionParams) : ℕ := 16 * (π.Kstar + 4)

/-- The initial additive error `E_(-1)`. -/
noncomputable def initialErrorBound (π : TransitionParams) : ℝ :=
  ((numMonomials π + π.Kstar ^ 2 + 2 : ℕ) : ℝ) / Nstar π.t

/-- The phase error bound `E_h`, at level `h ≥ 0`. -/
noncomputable def errorBound (π : TransitionParams) (h : ℕ) : ℝ :=
  ((B0 π + 1 : ℕ) : ℝ) ^ (h + 1) * initialErrorBound π

/-- The setup distance `δ₀`, allowing prime exhaustion, collision and unit exhaustion. -/
noncomputable def setupError (P : PrimeSampler) (t : ℕ) : ℝ :=
  P.dummyBound t + Real.exp (-2 * (t : ℝ) ^ 2)

/-- `def:se-params`, short-exponent write-up s3_params.tex at a7d4e8d8.
The prime lists are canonical bounded searches. The algorithms use items (1)–(6).
The precision bounds and the real-valued hardness and setup-error quantities of
items (7)–(8) serve only the analysis. -/
structure SchemeParams where
  v : ℕ
  ell : ℕ
  t : ℕ
  y : ℕ
  Kstar : ℕ
  Plist : List ℕ
  T : ℕ
  y' : ℕ
  Rlist : List ℕ
  Gamma : ℕ
  H : ℕ
  Xi : ℕ
  A : ℕ
  W : ℕ → ℕ
  d : ℕ
  nu : ℕ

namespace SchemeParams

variable (p : SchemeParams)

/-- The transition parameters used at every key index. -/
def toTransitionParams : TransitionParams where
  t := p.t
  ell := p.ell
  Kstar := p.Kstar
  T := p.T
  P := p.Plist.toFinset
  R := p.Rlist.toFinset
  W := p.W
  d := p.d

/-- The modulus lower bound. -/
abbrev Nstar : ℕ := LevelledHE.Nstar p.t

/-- The number of CRT primes. -/
abbrev K : ℕ := p.toTransitionParams.K

/-- The CRT prime product. -/
abbrev Q : ℕ := p.toTransitionParams.Q

/-- The exponent of the CRT product bound. -/
abbrev B : ℕ := TransitionParams.crtExponent p.ell p.t p.Kstar

/-- The decoder's width parameter. -/
def f : ℕ := Nat.clog 2 (64 * (p.t + 1))

/-- The decoder's level parameter. -/
abbrev Lambda : ℕ := paramΛ p.t

/-- The circuit's error multiplier. -/
abbrev B0 : ℕ := LevelledHE.SE.B0 p.toTransitionParams

/-- The number of monomials stored in a table. -/
abbrev J : ℕ := numMonomials p.toTransitionParams

/-- The number of key indices at depth bound `L`. -/
def M (L : ℕ) : ℕ := 1 + L * (p.Gamma + 1)

/-- The number of pairs in a levelled view, including the challenge. -/
def U (L : ℕ) : ℕ := 1 + (p.M L - 1) * p.J

end SchemeParams

/-- The values of `def:se-params` computed from the public scale `v`. -/
def paramsAtV (v : ℕ) : SchemeParams :=
  let ell := G.ceilSqrt (v ^ 3)
  let t := v ^ 4
  let y := 2 ^ Nat.clog 2 (64 * ell * t)
  let Kstar := 2 * y
  let Plist := takeUntilProductExceeds (TransitionParams.crtProductBound ell t Kstar)
    ((List.range' y y).filter Nat.Prime)
  let T := (ell + 1) * (2 * y - 2)
  let y' := 2 ^ Nat.clog 2 (max (2 ^ 16) (2 * Nat.clog 2 (T + 1)))
  let Rlist := takeUntilProductExceeds T
    ((List.range' 3 (y' - 1) 2).filter Nat.Prime)
  let Gamma := paramΓ t
  let H := paramH t
  let Xi := 2 ^ 18 * H * Kstar * Rlist.length
  let A := Nat.clog 2 Xi
  let W := fun r : ℕ => (r - 1) / 2 + r * G.ceilSqrt (ell * A)
  let d := 4 * (Rlist.map W).sum
  let nu := 2 ^ Nat.clog 2 (4096 * (v ^ 2 + 1))
  { v, ell, t, y, Kstar, Plist, T, y', Rlist, Gamma, H, Xi, A, W, d, nu }

/-- The parameters at security parameter `lam`. The formulas also totalize them at `lam = 0`. -/
def params (lam : ℕ) : SchemeParams := paramsAtV (logLam lam)

/-- The number of internal lanes for security parameter `lam` and depth bound `L`. -/
abbrev nuL := LevelledHE.nuL

/-- `def:se-tests`, short-exponent write-up s3_params.tex at a7d4e8d8. Tests using rational
inequalities are expressed by multiplication with positive denominators. Item (7)
is implied by item (2) and kept as in Part I. -/
structure SetupTestsOn (p : SchemeParams) : Prop where
  t_ge : 64 ≤ p.t
  Kstar_lt : p.Kstar < 2 ^ (p.t - 1)
  P_prod : 2 ^ p.B < p.Plist.prod
  R_prod : p.T < p.Rlist.prod
  arity_le : p.ell + 1 ≤ 4 * p.t
  dictionary_budget : p.J ≤ 2 ^ p.v
  winding : p.Kstar < p.Nstar ∧ 8 * p.Kstar < p.Nstar ^ 2
  precision : (p.Gamma + 1) * Nat.clog 2 (p.B0 + 1) +
    Nat.clog 2 (p.J + p.Kstar ^ 2 + 2) + 6 ≤ 2 * p.t - 2
  sampler_caps : 4096 * (3 * p.H * p.Kstar * p.Rlist.length * p.ell) < 2 ^ (p.t ^ 2)

instance (p : SchemeParams) : Decidable (SetupTestsOn p) :=
  decidable_of_iff
    (64 ≤ p.t ∧
      p.Kstar < 2 ^ (p.t - 1) ∧
      2 ^ p.B < p.Plist.prod ∧
      p.T < p.Rlist.prod ∧
      p.ell + 1 ≤ 4 * p.t ∧
      p.J ≤ 2 ^ p.v ∧
      (p.Kstar < p.Nstar ∧ 8 * p.Kstar < p.Nstar ^ 2) ∧
      (p.Gamma + 1) * Nat.clog 2 (p.B0 + 1) +
        Nat.clog 2 (p.J + p.Kstar ^ 2 + 2) + 6 ≤ 2 * p.t - 2 ∧
      4096 * (3 * p.H * p.Kstar * p.Rlist.length * p.ell) < 2 ^ (p.t ^ 2))
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩,
      fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩⟩

/-- Both sampler errors are negligible in the security parameter through `t = v⁴`. -/
def PrimeSampler.NegligibleErrors (P : PrimeSampler) : Prop :=
  Cslib.Crypto.Negligible (fun lam => Real.toNNReal (P.delta (params lam).t)) ∧
    Cslib.Crypto.Negligible (fun lam => Real.toNNReal (P.epsilon (params lam).t))

/-- The depth-independent tests at `lam`. -/
abbrev SetupTests (lam : ℕ) : Prop := SetupTestsOn (params lam)

/-- Decide the tests in order. The conjunction's decider stops at the first failure. -/
def paramsTestsPass (lam : ℕ) : Bool := decide (SetupTests lam)

/-- The explicit sufficient cutoff from `lem:se-tests`. The setup algorithms use the tests. -/
def setupCutoff : ℕ := 2 ^ ((2 : ℕ) ^ 512 - 1) - 1

end LevelledHE.SE

end
