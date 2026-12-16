module

public import LevelledHE.Defs.Params
public import LevelledHE.Defs.Assumptions
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Filter Asymptotics

/-- `lem:param-asymptotics`, paper-v2 p1_levelled.tex at f8b6d4a6. Fix a template and put
`v = ⌈log₂(λ+2)⌉`. In (a) the constants are uniform over field primes at every sufficiently large
`λ`. The statement uses `v` and `log₂ v`, of the same orders as `log λ` and `log log λ`.
It writes the bound on `Γ log(B₀+1)` using `(Γ+1)⌈log(B₀+1)⌉`, which has the same order.
(b) Test (5) always holds, both inequalities in test (3) hold whenever `t ≥ 64`, and all ten tests
eventually hold. (c) The four ratios, with denominator `v`, tend uniformly to infinity and
`r ≤ (log₂ n_r)²` eventually. The proof is in paper-v2 app_params.tex at f8b6d4a6. -/
def lem_param_asymptotics : Prop :=
  ∀ (εD δ εL : ℝ) (α θ δ' : ℚ), IsTemplate εD δ εL α θ δ' →
    let P : ℕ → SchemeParams := params α θ δ'
    let v : ℕ → ℝ := fun lam => logLam lam
    let logv : ℕ → ℝ := fun lam => Real.logb 2 (v lam)
    let weightExponent : ℝ := (α : ℝ) * (1 - (δ' : ℝ))
    -- (a)
    ((fun lam => ((P lam).t : ℝ)) =Θ[atTop] fun lam => v lam ^ (θ : ℝ)) ∧
    (∃ C : ℝ, ∀ᶠ lam in atTop, ∀ r ∈ (P lam).Rlist, (r : ℝ) ≤ C * logv lam) ∧
    ((fun lam => ((P lam).Rlist.length : ℝ)) =O[atTop] logv) ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ lam in atTop, ∀ r ∈ (P lam).Rlist,
      c * v lam ^ (α : ℝ) ≤ ((P lam).n r : ℝ) ∧
      ((P lam).n r : ℝ) ≤ C * v lam ^ (α : ℝ)) ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ lam in atTop, ∀ r ∈ (P lam).Rlist,
      c * v lam ^ weightExponent ≤ ((P lam).d r : ℝ) * (P lam).tau r ∧
      ((P lam).d r : ℝ) * (P lam).tau r ≤ C * v lam ^ weightExponent) ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ lam in atTop, ∀ r ∈ (P lam).Rlist,
      c * v lam ^ weightExponent ≤ ((P lam).w r : ℝ) ∧
      ((P lam).w r : ℝ) ≤ C * v lam ^ weightExponent) ∧
    ((fun lam => (numVars (P lam).toTransitionParams : ℝ)) =O[atTop]
      fun lam => v lam ^ (α : ℝ) * logv lam ^ 2) ∧
    (∃ C : ℝ, ∀ᶠ lam in atTop, ∀ r ∈ (P lam).Rlist,
      let bound := C * v lam ^ (weightExponent / 2) * logv lam ^ ((3 : ℝ) / 2)
      ((P lam).W r : ℝ) ≤ bound ∧ ((P lam).g r : ℝ) ≤ bound) ∧
    ((fun lam => ((((P lam).Gamma + 1) *
        Nat.clog 2 (B0 (P lam).toTransitionParams + 1) : ℕ) : ℝ)) =O[atTop]
      fun lam => logv lam ^ 4) ∧
    -- (b)
    (∀ lam, ∀ r ∈ (P lam).Rlist, 4 * (P lam).t ≤ 2 * (P lam).n r + 1) ∧
    (∀ lam, 64 ≤ (P lam).t →
      TransitionParams.crtProductBound (P lam).t (P lam).Kstar < (P lam).Plist.prod) ∧
    (∀ lam, 64 ≤ (P lam).t → (P lam).T < (P lam).Rlist.prod) ∧
    (∀ᶠ lam in atTop, SetupTests α θ δ' lam) ∧
    -- (c)
    Tendsto (fun lam => dcrExponent εD (P lam).t / v lam) atTop atTop ∧
    (∀ M : ℝ, ∀ᶠ lam in atTop, ∀ r ∈ (P lam).Rlist, M ≤ ((P lam).n r : ℝ) ^ εL / v lam) ∧
    (∀ M : ℝ, ∀ᶠ lam in atTop, ∀ r ∈ (P lam).Rlist, M ≤ ((P lam).n r : ℝ) / v lam) ∧
    (∀ M : ℝ, ∀ᶠ lam in atTop, ∀ r ∈ (P lam).Rlist,
      M ≤ ((P lam).d r : ℝ) * (P lam).tau r / v lam) ∧
    (∀ᶠ lam in atTop, ∀ r ∈ (P lam).Rlist, (r : ℝ) ≤ Real.logb 2 ((P lam).n r) ^ 2)

end LevelledHE.Statements

end
