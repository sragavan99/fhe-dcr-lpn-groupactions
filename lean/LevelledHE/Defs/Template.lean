module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order

/-!
# Templates

`def:params`, paper-v2 p1_levelled.tex at f8b6d4a6. A rational triple `(α, θ, δ')` is a template
for `(ε_D, δ, ε_L)` when it satisfies the exponent conditions
`θ ≥ 1`, `θ ε_D > 1`, `α ≥ θ`, `α ε_L > 1`, `0 < δ' ≤ δ`, `α(1-δ) > 1` and
`α(1-δ') < 2`. The existence claim is `lem:window`, and `thm:p1-levelled` fixes `θ` in advance.
-/

@[expose] public section

namespace LevelledHE

/-- **A template `(α, θ, δ')` for `(ε_D, δ, ε_L)`**, `def:params`, paper-v2 p1_levelled.tex at
f8b6d4a6. The fields give the seven exponent conditions, with separate bounds for `δ'`. -/
structure IsTemplate (εD δ εL : ℝ) (α θ δ' : ℚ) : Prop where
  /-- `θ ≥ 1`. -/
  one_le_theta : 1 ≤ θ
  /-- `θ ε_D > 1`. -/
  one_lt_theta_mul_eps : 1 < (θ : ℝ) * εD
  /-- `α ≥ θ`. -/
  theta_le_alpha : θ ≤ α
  /-- `α ε_L > 1`. -/
  one_lt_alpha_mul_c : 1 < (α : ℝ) * εL
  /-- `δ' > 0`. -/
  delta'_pos : 0 < δ'
  /-- `δ' ≤ δ`. -/
  delta'_le_delta : (δ' : ℝ) ≤ δ
  /-- `α (1 - δ) > 1`. -/
  one_lt_alpha_mul : 1 < (α : ℝ) * (1 - δ)
  /-- `α (1 - δ') < 2`. -/
  alpha_mul_lt_two : α * (1 - δ') < 2

end LevelledHE

end
