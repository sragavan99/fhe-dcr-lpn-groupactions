module

public import LevelledHE.Defs.Template
public import LevelledHE.Statements.lem_window
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Sanity checks for `Defs/Template.lean`

Paper: `def:params`, first paragraph, and the exhibit after it: "`(α, θ, δ') = (9/2, 4, 3/5)` is a
template for `(ε_D, δ, ε_L) = (3/10, 3/5, 3/10)`: here `θ ε_D = 6/5`, `α ε_L = 27/20` and
`α (1 - δ) = 9/5`." Also `lem:window` at the boundary `min(ε_D, ε_L) = (1 - δ)/2`, where no template
exists; and templates with `δ' < δ`, where the last two conditions read `δ` and `δ'` respectively, so
that the two plausible mis-transcriptions exchanging them (mutants M1, M2) are told apart. The
boundaries of `θ ≥ 1`, `δ' > 0` and the strict `α ε_L > 1` are each isolated by an instance that meets
every other condition (gate 1a external audit, group 1, test F), and `lem_window` is pinned by a
transcription check (`Iff.rfl`), including its second clause, for every eligible `θ`.
-/

@[expose] public section

namespace LevelledHE.Sanity.Template

open LevelledHE

/-- **The paper's exhibit** is a template. -/
theorem exhibit : IsTemplate (3 / 10) (3 / 5) (3 / 10) (9 / 2) 4 (3 / 5) where
  one_le_theta := by norm_num
  one_lt_theta_mul_eps := by norm_num
  theta_le_alpha := by norm_num
  one_lt_alpha_mul_c := by norm_num
  delta'_pos := by norm_num
  delta'_le_delta := by norm_num
  one_lt_alpha_mul := by norm_num
  alpha_mul_lt_two := by norm_num

/-- `θ = 3` fails `θ ε_D > 1` (`9/10`). -/
theorem not_template_theta_three : ¬ IsTemplate (3 / 10) (3 / 5) (3 / 10) (9 / 2) 3 (3 / 5) :=
  fun h => by have := h.one_lt_theta_mul_eps; norm_num at this

/-- `α = 5` fails `α (1 - δ') < 2` (it is `2`). -/
theorem not_template_alpha_five : ¬ IsTemplate (3 / 10) (3 / 5) (3 / 10) 5 4 (3 / 5) :=
  fun h => by have := h.alpha_mul_lt_two; norm_num at this

/-- `δ' = 7/10 > δ` fails `δ' ≤ δ`. -/
theorem not_template_delta' : ¬ IsTemplate (3 / 10) (3 / 5) (3 / 10) (9 / 2) 4 (7 / 10) :=
  fun h => by have := h.delta'_le_delta; norm_num at this

/-- `θ = 5 > α = 9/2` fails `α ≥ θ`. -/
theorem not_template_theta_gt_alpha : ¬ IsTemplate (3 / 10) (3 / 5) (3 / 10) (9 / 2) 5 (3 / 5) :=
  fun h => by have := h.theta_le_alpha; norm_num at this

/-- `ε_L = 1/5` fails `α ε_L > 1` (`9/10`). -/
theorem not_template_epsL : ¬ IsTemplate (3 / 10) (3 / 5) (1 / 5) (9 / 2) 4 (3 / 5) :=
  fun h => by have := h.one_lt_alpha_mul_c; norm_num at this

/-- `α = 2` with `δ = 3/5` fails `α (1 - δ) > 1` (`4/5`), whatever the other entries. -/
theorem not_template_alpha_two (θ δ' : ℚ) : ¬ IsTemplate (3 / 10) (3 / 5) (3 / 10) 2 θ δ' :=
  fun h => by have := h.one_lt_alpha_mul; norm_num at this

/-- **`lem:window` at the boundary.** For `(ε_D, δ, ε_L) = (1/5, 3/5, 3/10)` we have
`min(ε_D, ε_L) = 1/5 = (1 - δ)/2`, and no template exists: `α (1 - δ) ≤ α (1 - δ') < 2` gives
`α < 5`, while `θ ε_D > 1` and `α ≥ θ` give `α > 5`. -/
theorem no_template_at_boundary (α θ δ' : ℚ) : ¬ IsTemplate (1 / 5) (3 / 5) (3 / 10) α θ δ' := by
  intro h
  have h1 := h.one_lt_theta_mul_eps
  have h2 : (θ : ℝ) ≤ α := by exact_mod_cast h.theta_le_alpha
  have h3 : ((α * (1 - δ') : ℚ) : ℝ) < 2 := by exact_mod_cast h.alpha_mul_lt_two
  have h4 := h.delta'_le_delta
  have h5 : (0 : ℝ) < α := by linarith [h.one_lt_alpha_mul]
  push_cast at h3
  nlinarith

/-- Mutant: `α (1 - δ') ≤ 2`. It accepts `α = 5`, which the paper's strict condition rejects. -/
structure IsTemplateLe (εD δ εL : ℝ) (α θ δ' : ℚ) : Prop where
  one_le_theta : 1 ≤ θ
  one_lt_theta_mul_eps : 1 < (θ : ℝ) * εD
  theta_le_alpha : θ ≤ α
  one_lt_alpha_mul_c : 1 < (α : ℝ) * εL
  delta'_pos : 0 < δ'
  delta'_le_delta : (δ' : ℝ) ≤ δ
  one_lt_alpha_mul : 1 < (α : ℝ) * (1 - δ)
  alpha_mul_le_two : α * (1 - δ') ≤ 2

theorem mutant_isTemplateLe : IsTemplateLe (3 / 10) (3 / 5) (3 / 10) 5 4 (3 / 5) where
  one_le_theta := by norm_num
  one_lt_theta_mul_eps := by norm_num
  theta_le_alpha := by norm_num
  one_lt_alpha_mul_c := by norm_num
  delta'_pos := by norm_num
  delta'_le_delta := by norm_num
  one_lt_alpha_mul := by norm_num
  alpha_mul_le_two := by norm_num

/-- Mutant: `δ' < δ` (strict). It rejects the exhibit, where `δ' = δ`, as the paper allows ("when
`δ` is rational one may take `δ' = δ`"). -/
def IsTemplateStrictDelta (εD δ εL : ℝ) (α θ δ' : ℚ) : Prop :=
  IsTemplate εD δ εL α θ δ' ∧ (δ' : ℝ) < δ

theorem mutant_isTemplateStrictDelta :
    ¬ IsTemplateStrictDelta (3 / 10) (3 / 5) (3 / 10) (9 / 2) 4 (3 / 5) :=
  fun h => by have := h.2; norm_num at this

/-- Mutant: `θ ε_D ≥ 1`. It accepts `θ = 10/3` (`θ ε_D = 1`), which the real definition rejects. -/
def IsTemplateWeakTheta (εD δ εL : ℝ) (α θ δ' : ℚ) : Prop :=
  1 ≤ θ ∧ 1 ≤ (θ : ℝ) * εD ∧ θ ≤ α ∧ 1 < (α : ℝ) * εL ∧ 0 < δ' ∧ (δ' : ℝ) ≤ δ ∧
    1 < (α : ℝ) * (1 - δ) ∧ α * (1 - δ') < 2

theorem mutant_isTemplateWeakTheta :
    IsTemplateWeakTheta (3 / 10) (3 / 5) (3 / 10) (9 / 2) (10 / 3) (3 / 5) ∧
      ¬ IsTemplate (3 / 10) (3 / 5) (3 / 10) (9 / 2) (10 / 3) (3 / 5) :=
  ⟨by norm_num [IsTemplateWeakTheta], fun h => by have := h.one_lt_theta_mul_eps; norm_num at this⟩

/-! ### Templates with `δ' < δ` -/

/-- **A template with `δ' < δ`**: `(α, θ, δ') = (9/2, 4, 4/7)` for `(3/10, 3/5, 3/10)`, with
`α (1 - δ) = 9/5 > 1` and `α (1 - δ') = 27/14 < 2`. (Every fixed numerical example above has
`δ' = δ` or fails `δ' ≤ δ`, so none of them tells `δ` from `δ'` in the last two conditions; the
quantified negatives above, `not_template_alpha_two` and `no_template_at_boundary`, range over all
`δ'` but fail through a condition that the exchange does not touch.) -/
theorem exhibit_delta'_lt : IsTemplate (3 / 10) (3 / 5) (3 / 10) (9 / 2) 4 (4 / 7) where
  one_le_theta := by norm_num
  one_lt_theta_mul_eps := by norm_num
  theta_le_alpha := by norm_num
  one_lt_alpha_mul_c := by norm_num
  delta'_pos := by norm_num
  delta'_le_delta := by norm_num
  one_lt_alpha_mul := by norm_num
  alpha_mul_lt_two := by norm_num

/-- `(4, 4, 2/5)` is not a template for `(3/10, 3/5, 3/10)`: it meets every condition but the last,
`α (1 - δ') = 12/5 ≥ 2` (while `α (1 - δ) = 8/5 < 2`). -/
theorem not_template_4_4_2_5 : ¬ IsTemplate (3 / 10) (3 / 5) (3 / 10) 4 4 (2 / 5) :=
  fun h => by have := h.alpha_mul_lt_two; norm_num at this

/-- Mutant M2: the last condition with `δ` in place of `δ'`, `α (1 - δ) < 2`. -/
structure IsTemplateM2 (εD δ εL : ℝ) (α θ δ' : ℚ) : Prop where
  one_le_theta : 1 ≤ θ
  one_lt_theta_mul_eps : 1 < (θ : ℝ) * εD
  theta_le_alpha : θ ≤ α
  one_lt_alpha_mul_c : 1 < (α : ℝ) * εL
  delta'_pos : 0 < δ'
  delta'_le_delta : (δ' : ℝ) ≤ δ
  one_lt_alpha_mul : 1 < (α : ℝ) * (1 - δ)
  alpha_mul_lt_two : (α : ℝ) * (1 - δ) < 2

/-- **M2 differs from `IsTemplate`**: it accepts `(4, 4, 2/5)` for `(3/10, 3/5, 3/10)`, which
`IsTemplate` rejects (`not_template_4_4_2_5`). -/
theorem mutant_isTemplateM2 : IsTemplateM2 (3 / 10) (3 / 5) (3 / 10) 4 4 (2 / 5) ∧
    ¬ IsTemplate (3 / 10) (3 / 5) (3 / 10) 4 4 (2 / 5) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩, not_template_4_4_2_5⟩

/-- Mutant M1: the sixth condition with `δ'` in place of `δ`, `α (1 - δ') > 1`. -/
structure IsTemplateM1 (εD δ εL : ℝ) (α θ δ' : ℚ) : Prop where
  one_le_theta : 1 ≤ θ
  one_lt_theta_mul_eps : 1 < (θ : ℝ) * εD
  theta_le_alpha : θ ≤ α
  one_lt_alpha_mul_c : 1 < (α : ℝ) * εL
  delta'_pos : 0 < δ'
  delta'_le_delta : (δ' : ℝ) ≤ δ
  one_lt_alpha_mul : 1 < (α : ℝ) * (1 - δ')
  alpha_mul_lt_two : α * (1 - δ') < 2

/-- **M1 differs from `IsTemplate`**: it accepts `(2, 2, 1/4)` for `(ε_D, δ, ε_L) = (3/5, 1/2, 3/5)`,
where `α (1 - δ') = 3/2 > 1` but `α (1 - δ) = 1`, so `IsTemplate` rejects it. -/
theorem mutant_isTemplateM1 : IsTemplateM1 (3 / 5) (1 / 2) (3 / 5) 2 2 (1 / 4) ∧
    ¬ IsTemplate (3 / 5) (1 / 2) (3 / 5) 2 2 (1 / 4) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩, fun h => by have := h.one_lt_alpha_mul; norm_num at this⟩

/-! ### The boundaries of `θ ≥ 1`, `δ' > 0` and `α ε_L > 1`

In the order `(ε_D, δ, ε_L)` and `(α, θ, δ')`. Each negative instance meets the seven other
conditions, so it isolates one boundary: `≤` read as `<` in `θ ≥ 1`, a missing `δ' > 0`, and `>`
read as `≥` in `α ε_L > 1` would each accept it. -/

/-- `(2, 1, 1/4)` is a template for `(2, 1/4, 1)`, with `θ = 1` on the boundary of `θ ≥ 1`. -/
theorem template_theta_one : IsTemplate 2 (1 / 4) 1 2 1 (1 / 4) where
  one_le_theta := by norm_num
  one_lt_theta_mul_eps := by norm_num
  theta_le_alpha := by norm_num
  one_lt_alpha_mul_c := by norm_num
  delta'_pos := by norm_num
  delta'_le_delta := by norm_num
  one_lt_alpha_mul := by norm_num
  alpha_mul_lt_two := by norm_num

/-- `θ = 3/4` fails only `θ ≥ 1` (`θ ε_D = 3/2`, `α (1 - δ) = α (1 - δ') = 3/2`). -/
theorem only_one_le_theta_fails : ¬ IsTemplate 2 (1 / 4) 1 2 (3 / 4) (1 / 4) ∧
    (1 < (((3 / 4 : ℚ) : ℝ)) * 2 ∧ (3 / 4 : ℚ) ≤ 2 ∧ 1 < ((2 : ℚ) : ℝ) * 1 ∧ (0 : ℚ) < 1 / 4 ∧
      (((1 / 4 : ℚ) : ℝ)) ≤ 1 / 4 ∧ 1 < ((2 : ℚ) : ℝ) * (1 - 1 / 4) ∧
      (2 : ℚ) * (1 - 1 / 4) < 2) :=
  ⟨fun h => by have := h.one_le_theta; norm_num at this, by norm_num⟩

/-- `δ' = 0` fails only `δ' > 0` (`α (1 - δ) = 9/8`, `α (1 - δ') = 3/2`). -/
theorem only_delta'_pos_fails : ¬ IsTemplate 2 (1 / 4) 1 (3 / 2) 1 0 ∧
    ((1 : ℚ) ≤ 1 ∧ 1 < (((1 : ℚ) : ℝ)) * 2 ∧ (1 : ℚ) ≤ 3 / 2 ∧ 1 < (((3 / 2 : ℚ) : ℝ)) * 1 ∧
      (((0 : ℚ) : ℝ)) ≤ 1 / 4 ∧ 1 < (((3 / 2 : ℚ) : ℝ)) * (1 - 1 / 4) ∧
      (3 / 2 : ℚ) * (1 - 0) < 2) :=
  ⟨fun h => by have := h.delta'_pos; norm_num at this, by norm_num⟩

/-- `(3, 2, 1/2)` for `(1, 1/2, 1/3)` fails only `α ε_L > 1`, at equality (`α ε_L = 1`). -/
theorem only_one_lt_alpha_mul_c_fails : ¬ IsTemplate 1 (1 / 2) (1 / 3) 3 2 (1 / 2) ∧
    ((1 : ℚ) ≤ 2 ∧ 1 < (((2 : ℚ) : ℝ)) * 1 ∧ (2 : ℚ) ≤ 3 ∧ (((3 : ℚ) : ℝ)) * (1 / 3) = 1 ∧
      (0 : ℚ) < 1 / 2 ∧ (((1 / 2 : ℚ) : ℝ)) ≤ 1 / 2 ∧ 1 < (((3 : ℚ) : ℝ)) * (1 - 1 / 2) ∧
      (3 : ℚ) * (1 - 1 / 2) < 2) :=
  ⟨fun h => by have := h.one_lt_alpha_mul_c; norm_num at this, by norm_num⟩

/-! ### `lem_window` written out -/

/-- **`lem_window` is the statement written out** (gate 1a external audit, group 1): the
equivalence on the positive domain, and, under the strict minimum bound, an eligible rational `θ`
and a completion `(α, δ')` for **every** eligible `θ` (the form the proof of `thm:p1-levelled` uses with
the prescribed `θ`). -/
theorem lem_window_iff : Statements.lem_window ↔
    ∀ εD δ εL : ℝ, 0 < δ → δ < 1 → 0 < εD → 0 < εL →
      ((∃ α θ δ' : ℚ, IsTemplate εD δ εL α θ δ') ↔ (1 - δ) / 2 < min εD εL) ∧
      ((1 - δ) / 2 < min εD εL →
        (∃ θ : ℚ, 1 ≤ θ ∧ 1 / εD < θ ∧ (θ : ℝ) < 2 / (1 - δ)) ∧
        ∀ θ : ℚ, 1 ≤ θ → 1 / εD < θ → (θ : ℝ) < 2 / (1 - δ) →
          ∃ α δ' : ℚ, IsTemplate εD δ εL α θ δ') :=
  Iff.rfl

end LevelledHE.Sanity.Template

end
