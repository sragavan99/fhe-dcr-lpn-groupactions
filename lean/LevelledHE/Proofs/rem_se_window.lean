module

public import LevelledHE.Statements.rem_se_window
public import LevelledHE.Lib.SEParams.Scale
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace LevelledHE

open SE Lib.SEParams Filter Asymptotics

theorem rem_se_window : Statements.rem_se_window := by
  let b (v : ℕ) := (v : ℝ) ^ (3 / 2 : ℝ)
  have hbounds (v : ℕ) (hv : 1 ≤ v) : b v ≤ (paramsAtV v).ell ∧
      ((paramsAtV v).ell : ℝ) ≤ 2 * b v := by
    have h := ell_real_bounds v
    have hb : 1 ≤ b v := Real.one_le_rpow (by exact_mod_cast hv) (by norm_num)
    exact ⟨h.1, by linarith only [h.2, hb]⟩
  refine ⟨⟨isBigO_iff.mpr ⟨2, ?_⟩, isBigO_iff.mpr ⟨1, ?_⟩⟩,
    fun _ => rfl, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with v hv
    change ‖((paramsAtV v).ell : ℝ)‖ ≤ 2 * ‖b v‖
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ b v by positivity),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (paramsAtV v).ell)] using (hbounds v hv).2
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with v hv
    change ‖b v‖ ≤ 1 * ‖((paramsAtV v).ell : ℝ)‖
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ b v by positivity),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (paramsAtV v).ell)] using (hbounds v hv).1
  · intro ε hε
    have hratio (v : ℕ) (hv : 1 ≤ v) :
        (b v) ^ ε / (v : ℝ) = (v : ℝ) ^ (3 / 2 * ε - 1) := by
      dsimp only [b]
      rw [← Real.rpow_mul (by positivity), Real.rpow_sub (by exact_mod_cast
        (show 0 < v by omega)), Real.rpow_one]
    constructor
    · intro hlim
      by_contra! h
      have hbound : ∀ᶠ v : ℕ in atTop,
          seddhExponent ε (paramsAtV v).ell / (v : ℝ) ≤ (2 : ℝ) ^ ε := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with v hv
        have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
        have hu := Real.rpow_le_rpow (Nat.cast_nonneg _) (hbounds v hv).2 hε.le
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hu
        calc
          _ ≤ ((2 : ℝ) ^ ε * (b v) ^ ε) / (v : ℝ) :=
            div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)
          _ = (2 : ℝ) ^ ε * (v : ℝ) ^ (3 / 2 * ε - 1) := by
            rw [mul_div_assoc, hratio v hv]
          _ ≤ (2 : ℝ) ^ ε := by
            nth_rw 2 [← mul_one ((2 : ℝ) ^ ε)]
            gcongr
            simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hvR
              (show 3 / 2 * ε - 1 ≤ 0 by linarith)
      have hlt := hlim.eventually_gt_atTop ((2 : ℝ) ^ ε)
      obtain ⟨v, h₁, h₂⟩ := (hbound.and hlt).exists
      exact (not_lt_of_ge h₁) h₂
    · intro h
      refine tendsto_atTop_mono' atTop ?_
        ((tendsto_rpow_atTop (show 0 < 3 / 2 * ε - 1 by linarith)).comp
          tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with v hv
      change (v : ℝ) ^ (3 / 2 * ε - 1) ≤
        ((paramsAtV v).ell : ℝ) ^ ε / (v : ℝ)
      rw [← hratio v hv]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (hbounds v hv).1 hε.le) (Nat.cast_nonneg _)

end LevelledHE

end
