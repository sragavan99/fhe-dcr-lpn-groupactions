module

public import LevelledHE.Defs.SE.Params
public import LevelledHE.Sanity.SE.PrimeSampler
public import LevelledHE.Sanity.P2.Params
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace LevelledHE.SE.Sanity

/-- Small explicit parameters for individual definitions, independent of the setup cutoff. -/
def toyParams : SchemeParams where
  v := 3
  ell := 6
  t := 20
  y := 16
  Kstar := 32
  Plist := [17, 19]
  T := 210
  y' := 2 ^ 16
  Rlist := [3, 5, 7, 11]
  Gamma := 2
  H := 1
  Xi := 2 ^ 18 * 32 * 4
  A := 25
  W := fun r => r
  d := 2
  nu := 65536

example :
    toyParams.toTransitionParams.ell = 6 ∧ toyParams.toTransitionParams.t = 20 ∧
    toyParams.toTransitionParams.W 3 = 3 ∧ toyParams.toTransitionParams.W 5 = 5 ∧
    toyParams.K = 2 ∧ toyParams.Q = 323 ∧ toyParams.B = 602 ∧ toyParams.Nstar = 2 ^ 38 := by
  decide

example : Var toyParams.toTransitionParams = Fin 6 := rfl

example : TransitionParams.crtProductBound 6 20 32 = 2 ^ 602 := by
  have h : TransitionParams.crtExponent 6 20 32 = 602 := by decide
  simp only [TransitionParams.crtProductBound, h]

/-- The selected product includes the always-selected factor in its exponent. -/
example : TransitionParams.crtExponent 6 20 32 ≠ 6 * (4 * 20 + Nat.clog 2 33) := by decide

example :
    toyParams.J = 22 ∧ (dictionary toyParams.toTransitionParams).card = 22 ∧
    (dictionaryList toyParams.toTransitionParams).length = 22 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold dictionaryList P2.monomialDictionaryList
  rw [Finset.length_sort]
  decide

example :
    dictionaryList ({ toyParams with ell := 4 }.toTransitionParams) =
      ([∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] :
        List (Finset (Fin 4))) :=
  LevelledHE.Sanity.P2.Params.capped_dictionary_order

/-- The dictionary omits triples at degree two, but it includes all singletons. -/
example :
    ({5} : Finset (Fin 6)) ∈ dictionary toyParams.toTransitionParams ∧
    ({0, 1, 2} : Finset (Fin 6)) ∉
      dictionary toyParams.toTransitionParams := by
  change ({5} : Finset (Fin 6)) ∈ P2.monomialDictionary 6 2 ∧
    ({0, 1, 2} : Finset (Fin 6)) ∉ P2.monomialDictionary 6 2
  decide

/-- The second candidate is odd and in range but shares the CRT prime 17. -/
example :
    IsKeyModulus toyParams.toTransitionParams (toyParams.Nstar + 1) ∧
    ¬ IsKeyModulus toyParams.toTransitionParams (toyParams.Nstar + 21) := by decide

example : ¬ toyParams.toTransitionParams.Admissible := fun h =>
  (by decide : ¬ 64 ≤ 20) h.t_ge

example :
    toyParams.f = 11 ∧ toyParams.Lambda = 6401 ∧ toyParams.B0 = 576 ∧
    toyParams.M 2 = 7 ∧ toyParams.U 2 = 133 ∧ nuL 1 4 = 65536 := by decide

theorem toy_initial_error :
    initialErrorBound toyParams.toTransitionParams = (1048 : ℝ) / (2 : ℝ) ^ (38 : ℕ) := by
  have h : numMonomials toyParams.toTransitionParams = 22 := by decide
  rw [initialErrorBound, h]
  norm_num [toyParams, SchemeParams.toTransitionParams, LevelledHE.Nstar]

example :
    errorBound toyParams.toTransitionParams 0 =
      (577 : ℝ) * ((1048 : ℝ) / (2 : ℝ) ^ (38 : ℕ)) := by
  rw [errorBound, toy_initial_error]
  norm_num [B0, toyParams, SchemeParams.toTransitionParams]

example : setupError toySampler 3 = 1 / 2 + Real.exp (-18) := by
  norm_num [setupError, PrimeSampler.dummyBound, toySampler]

/-- Rounding up the exponent length at v = 2 gives three instead of the floor two. -/
example :
    (params 1).v = 2 ∧ (params 1).ell = 3 ∧ (params 1).ell ≠ Nat.sqrt (2 ^ 3) ∧
    (paramsAtV 3).t = 81 ∧ (paramsAtV 3).y = 32768 ∧ (paramsAtV 3).nu = 65536 := by
  have h₈ : Nat.sqrt 8 = 2 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have h₂₇ : Nat.sqrt 27 = 5 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have h₁ : (params 1).ell = 3 := by
    change G.ceilSqrt 8 = 3
    norm_num [G.ceilSqrt, h₈]
  have hᵧ : (paramsAtV 3).y = 32768 := by
    change 2 ^ Nat.clog 2 (64 * G.ceilSqrt 27 * 81) = 32768
    have h : G.ceilSqrt 27 = 6 := by norm_num [G.ceilSqrt, h₂₇]
    rw [h]
    decide
  exact ⟨by decide, h₁, by rw [h₁]; exact fun he => (by decide : (3 : ℕ) ≠ 2) (he.trans h₈),
    by decide, hᵧ, by decide⟩

/-- The ordered prefix includes the prime which takes the product over the bound. -/
example : (paramsAtV 1).Plist = [67, 71, 73, 79] := by decide

-- These definitional equalities avoid building a large prime list in the kernel.
example (v : ℕ) :
    let p := paramsAtV v
    p.Rlist = takeUntilProductExceeds p.T ((List.range' 3 (p.y' - 1) 2).filter Nat.Prime) := rfl

example (v : ℕ) : (paramsAtV v).Gamma = paramΓ (paramsAtV v).t := rfl
example (v : ℕ) : (paramsAtV v).H = paramH (paramsAtV v).t := rfl
example (v : ℕ) :
    let p := paramsAtV v
    p.Xi = 2 ^ 18 * p.H * p.Kstar * p.Rlist.length := rfl
example (v : ℕ) : (paramsAtV v).A = Nat.clog 2 (paramsAtV v).Xi := by
  simp only [paramsAtV]
example (v r : ℕ) :
    let p := paramsAtV v
    p.W r = (r - 1) / 2 + r * G.ceilSqrt (p.ell * p.A) := by
  simp only [paramsAtV]
example (v : ℕ) :
    let p := paramsAtV v
    p.d = 4 * (p.Rlist.map p.W).sum := rfl

/-- Inputs used solely to exercise the nine test inequalities without a large prime search. -/
def toyPassingTests : SchemeParams :=
  { toyParams with
    t := 64
    Kstar := 20
    Plist := [2 ^ 1828]
    T := 10
    Rlist := [3, 5]
    Gamma := 0
    d := 1 }

set_option exponentiation.threshold 4096 in
example : SetupTestsOn toyPassingTests := by decide +kernel

-- Both modifications independently make a test fail.
set_option exponentiation.threshold 4096 in
example :
    ¬ SetupTestsOn { toyPassingTests with t := 63 } ∧
    ¬ SetupTestsOn { toyPassingTests with d := 2 } ∧
    paramsTestsPass 1 = false := by decide +kernel

/-- The same ceiling-log cutoff arithmetic at the small scale v = 8. -/
example : logLam (2 ^ (8 - 1) - 2) < 8 ∧ 8 ≤ logLam (2 ^ (8 - 1) - 1) := by decide

example : SetupTests 6 = SetupTestsOn (params 6) := rfl

end LevelledHE.SE.Sanity

end
