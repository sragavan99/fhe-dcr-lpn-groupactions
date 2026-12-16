module

public import LevelledHE.Defs.G.DDH
public import LevelledHE.Defs.G.Params

@[expose] public section

namespace LevelledHE.Statements

open G
open scoped Asymptotics

/-- `lem:g-params`, paper-v3 g_setup.tex at 42f397fa.
The growth and parameter conditions of the appendix `app_g_params.tex`. The dictionary
inequality is written `J ≤ 2^v`, the integer form of `log₂ J ≤ v`. The ordered dictionary
has the defined cardinality for every parameter. The action sets its own eventual threshold. -/
def lem_g_params : Prop :=
  (∀ lam : ℕ,
    let p := G.params lam
    p.v ^ 4 + 8 ≤ p.b ∧ p.b ≤ 2 ^ (12 * p.v) + 8 ∧
      (Real.logb 2 p.v) ^ (3 / 2 : ℝ) ≤ Real.logb 2 (p.b - 8 : ℕ) ∧
      (1 ≤ lam → 2 ≤ p.v) ∧ p.dictionaryList.length = p.J) ∧
  ((fun lam : ℕ => Real.logb 2 (G.params lam).b) =O[Filter.atTop]
    (fun lam : ℕ => (Real.logb 2 (G.params lam).v) ^ (3 / 2 : ℝ))) ∧
  (∀ c : ℝ, 0 < c → Filter.Tendsto
    (fun lam : ℕ => ((G.params lam).b : ℝ) ^ c / (G.params lam).v) Filter.atTop Filter.atTop) ∧
  Filter.Tendsto (fun lam : ℕ => (G.params lam).b) Filter.atTop Filter.atTop ∧
  (∀ εA : ℝ, 0 < εA → ∀ h : Polynomial ℝ, (∀ lam : ℕ, 0 < h.eval (lam : ℝ)) →
    ∀ᶠ lam : ℕ in Filter.atTop,
      let b := (G.params lam).b
      h.eval (lam : ℝ) ≤ 2 ^ ddhExponent b εA ∧
        2 ^ (-ddhExponent b εA) ≤ 1 / h.eval (lam : ℝ) ∧
        setupError b ≤ 1 / h.eval (lam : ℝ) ∧ h.eval (lam : ℝ) * actionError b ≤ 1 / h.eval (lam : ℝ)) ∧
  (∀ᶠ lam in Filter.atTop,
    let p := G.params lam
    p.J ≤ 2 ^ p.v ∧ 2 ^ 14 * p.J ≤ 2 ^ (p.b - 1) ∧
      actionError p.b * (p.primes.sum : ℝ) ≤ 1 / 1000) ∧
  ∀ F : ActionFamily, ∀ᶠ lam in Filter.atTop, F.BoundsHoldAt (G.params lam).b

end LevelledHE.Statements
