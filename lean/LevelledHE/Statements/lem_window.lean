module

public import LevelledHE.Defs.Template

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE

/-- `lem:window`, paper-v2 p1_levelled.tex at f8b6d4a6. Let `0 < δ < 1` and `ε_D, ε_L > 0`.
A template for `(ε_D, δ, ε_L)` exists exactly when `min(ε_D, ε_L) > (1 - δ)/2`. Under this
inequality, rational `θ ≥ 1` with `1/ε_D < θ < 2/(1-δ)` exist, and every such `θ` extends to a
template `(α, θ, δ')`. The second clause allows `thm:p1-levelled` to fix `θ` first. -/
def lem_window : Prop :=
  ∀ εD δ εL : ℝ, 0 < δ → δ < 1 → 0 < εD → 0 < εL →
    ((∃ α θ δ' : ℚ, IsTemplate εD δ εL α θ δ') ↔ (1 - δ) / 2 < min εD εL) ∧
    ((1 - δ) / 2 < min εD εL →
      (∃ θ : ℚ, 1 ≤ θ ∧ 1 / εD < θ ∧ (θ : ℝ) < 2 / (1 - δ)) ∧
      ∀ θ : ℚ, 1 ≤ θ → 1 / εD < θ → (θ : ℝ) < 2 / (1 - δ) →
        ∃ α δ' : ℚ, IsTemplate εD δ εL α θ δ')

end LevelledHE.Statements

end
