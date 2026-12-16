module

public import LevelledHE.Statements.lem_window
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-! The exponent window, by density of the rationals. -/

@[expose] public section

namespace LevelledHE

theorem lem_window : Statements.lem_window := by
  intro εD δ εL hδ hδ₁ hD hL
  have hgap : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hinv {ε : ℝ} (hε : 0 < ε) (h : (1 - δ) / 2 < ε) : 1 / ε < 2 / (1 - δ) :=
    (div_lt_div_iff₀ hε hgap).2 (by linarith only [h])
  have complete (h : (1 - δ) / 2 < min εD εL) (θ : ℚ) (hθ : 1 ≤ θ)
      (hθD : 1 / εD < (θ : ℝ)) (hθδ : (θ : ℝ) < 2 / (1 - δ)) :
      ∃ α δ' : ℚ, IsTemplate εD δ εL α θ δ' := by
    have hLwin := hinv hL (h.trans_le (min_le_right εD εL))
    have hmid : 1 / (1 - δ) < 2 / (1 - δ) := div_lt_div_of_pos_right (by norm_num) hgap
    obtain ⟨α, hlo, hhi⟩ := exists_rat_btwn (max_lt hθδ (max_lt hmid hLwin))
    obtain ⟨hθα, hαδ, hαL⟩ := by simpa only [max_lt_iff] using hlo
    have hαδ₁ : 1 < (α : ℝ) * (1 - δ) := (div_lt_iff₀ hgap).mp hαδ
    have hαδ₂ : (α : ℝ) * (1 - δ) < 2 := (lt_div_iff₀ hgap).mp hhi
    have hα : 0 < (α : ℝ) := pos_of_mul_pos_left (lt_trans zero_lt_one hαδ₁) hgap.le
    have hδlo : 1 - 2 / (α : ℝ) < δ := by
      have : 1 - δ < 2 / (α : ℝ) := (lt_div_iff₀ hα).2 (by simpa [mul_comm] using hαδ₂)
      linarith only [this]
    obtain ⟨δ', hlo', hhi'⟩ := exists_rat_btwn (max_lt hδ hδlo)
    obtain ⟨hδ'₀, hδ'₁⟩ := max_lt_iff.mp hlo'
    refine ⟨α, δ', ⟨hθ, (div_lt_iff₀ hD).mp hθD, ?_, (div_lt_iff₀ hL).mp hαL,
      ?_, hhi'.le, hαδ₁, ?_⟩⟩
    · exact_mod_cast hθα.le
    · exact_mod_cast hδ'₀
    · have hre : (1 - (δ' : ℝ)) * (α : ℝ) < 2 :=
        (lt_div_iff₀ hα).mp (by linarith only [hδ'₁])
      exact_mod_cast (mul_comm (α : ℝ) (1 - (δ' : ℝ))) ▸ hre
  have chooseTheta (h : (1 - δ) / 2 < min εD εL) :
      ∃ θ : ℚ, 1 ≤ θ ∧ 1 / εD < (θ : ℝ) ∧ (θ : ℝ) < 2 / (1 - δ) := by
    have hone : (1 : ℝ) < 2 / (1 - δ) := (lt_div_iff₀ hgap).2 (by linarith only [hδ])
    obtain ⟨θ, hθ, hθ'⟩ := exists_rat_btwn (max_lt hone (hinv hD (h.trans_le (min_le_left _ _))))
    exact ⟨θ, by exact_mod_cast ((max_lt_iff.mp hθ).1).le, (max_lt_iff.mp hθ).2, hθ'⟩
  refine ⟨⟨?_, ?_⟩, fun h => ⟨chooseTheta h, complete h⟩⟩
  · rintro ⟨α, θ, δ', h⟩
    have hθ : (1 : ℝ) ≤ θ := by exact_mod_cast h.one_le_theta
    have hθα : (θ : ℝ) ≤ α := by exact_mod_cast h.theta_le_alpha
    have hα : 0 < (α : ℝ) := zero_lt_one.trans_le (hθ.trans hθα)
    have h' : (α : ℝ) * (1 - (δ' : ℝ)) < 2 := by exact_mod_cast h.alpha_mul_lt_two
    have hαδ : (α : ℝ) * (1 - δ) < 2 :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_left h.delta'_le_delta 1) hα.le).trans_lt h'
    have hlo : (1 - δ) / 2 < 1 / (α : ℝ) :=
      (div_lt_div_iff₀ (by norm_num) hα).2 (by linarith only [hαδ])
    have hD' : (1 : ℝ) < (α : ℝ) * εD :=
      h.one_lt_theta_mul_eps.trans_le (mul_le_mul_of_nonneg_right hθα hD.le)
    exact lt_min (hlo.trans ((div_lt_iff₀ hα).2 (by simpa [mul_comm] using hD')))
      (hlo.trans ((div_lt_iff₀ hα).2 (by simpa [mul_comm] using h.one_lt_alpha_mul_c)))
  · intro h
    obtain ⟨θ, hθ, hθD, hθδ⟩ := chooseTheta h
    obtain ⟨α, δ', h⟩ := complete h θ hθ hθD hθδ
    exact ⟨α, θ, δ', h⟩

end LevelledHE

end
