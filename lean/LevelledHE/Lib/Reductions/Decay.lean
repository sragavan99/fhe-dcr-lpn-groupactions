module

public import Cslib.Crypto.Negligible
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exponential estimates at parameter families that dominate the logarithm. -/

@[expose] public section

namespace LevelledHE.Lib.Reductions

open Cslib.Crypto Filter Real
open scoped NNReal

theorem tendsto_logb_two_nat : Tendsto (fun n : ℕ => logb 2 (n : ℝ)) atTop atTop :=
  (tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop

theorem eventually_mul_logb_le_of_le_div {f : ℕ → ℝ} {M : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, M ≤ f n / logb 2 (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, M * logb 2 (n : ℝ) ≤ f n := by
  filter_upwards [h, tendsto_logb_two_nat.eventually_gt_atTop 0] with n hn hlog
  exact (le_div_iff₀ hlog).mp hn

/-- An exponent above every fixed multiple of the logarithm dominates every fixed power. -/
theorem eventually_pow_le_two_rpow {f : ℕ → ℝ}
    (hf : ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, M * logb 2 (n : ℝ) ≤ f n) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k ≤ (2 : ℝ) ^ f n := by
  filter_upwards [hf k, eventually_gt_atTop 0] with n hn hn0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  calc
    (n : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * logb 2 (n : ℝ)) := by
      rw [mul_comm (k : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hnpos, Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ f n := (Real.rpow_le_rpow_left_iff (by norm_num)).mpr hn

/-- The negative exponential of an exponent that dominates the logarithm is negligible. -/
theorem negligible_rpow_neg_of_eventually_mul_logb_le {b : ℝ} (hb : 1 < b) {f : ℕ → ℝ}
    (hf : ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, M * logb 2 (n : ℝ) ≤ f n) :
    Negligible (fun n => Real.toNNReal (b ^ (-(f n)))) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hlog : 0 < logb 2 b := logb_pos (by norm_num) hb
  have hdom (M : ℝ) :
      ∀ᶠ n : ℕ in atTop, M * logb 2 (n : ℝ) ≤ f n * logb 2 b := by
    filter_upwards [hf (M / logb 2 b)] with n hn
    calc
      M * logb 2 (n : ℝ) = (M / logb 2 b * logb 2 (n : ℝ)) * logb 2 b := by
        field_simp
      _ ≤ f n * logb 2 b := mul_le_mul_of_nonneg_right hn hlog.le
  have hbound (k : ℕ) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k ≤ b ^ f n := by
    filter_upwards [eventually_pow_le_two_rpow hdom k] with n hn
    rwa [mul_comm (f n), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hb0] at hn
  rw [negligible_iff]
  intro k δ hδ
  have hlarge : ∀ᶠ n : ℕ in atTop, (δ : ℝ)⁻¹ < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  refine eventually_atTop.mp ?_
  filter_upwards [hbound (k + 1), hlarge, eventually_gt_atTop 0] with n hn hl hn0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hδpos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  apply NNReal.coe_lt_coe.mp
  push_cast
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg hb0.le _), Real.rpow_neg hb0.le]
  calc
    (n : ℝ) ^ k * (b ^ f n)⁻¹ ≤ (n : ℝ) ^ k * (((n : ℝ) ^ (k + 1))⁻¹) :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hn) (by positivity)
    _ = (n : ℝ)⁻¹ := by
      rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_comm ((n : ℝ) ^ k), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hnpos.ne'), mul_one]
    _ < (δ : ℝ) := (inv_lt_comm₀ hnpos hδpos).mpr hl

end LevelledHE.Lib.Reductions

end
