module

public import LevelledHE.Defs.Cycle
public import LevelledHE.Defs.Template
public import LevelledHE.Statements.lem_admissible
public import LevelledHE.Statements.lem_param_asymptotics
import LevelledHE.Lib.Params.Scale
import LevelledHE.Lib.Reductions.Decay
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The sampling error admits the log-square bound from the closed-scheme proof. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib.Crypto Filter Asymptotics
open scoped NNReal

private theorem tendsto_logLam : Tendsto (fun n : ℕ => (logLam n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop (Lib.Params.logLam_bounds.mono fun _ h => h.1)
    Lib.Params.tendsto_logSize

private theorem ordinary_width_overhead_littleO (S : LevelledSetup)
    (hθ : 1 ≤ S.theta)
    (hV : (fun lam => (numVars (S.tp lam) : ℝ)) =O[atTop]
      fun lam => (logLam lam : ℝ) ^ (S.alpha : ℝ) * Real.logb 2 (logLam lam : ℝ) ^ 2) :
    (fun lam => (((4 * (S.prm lam).t + 1) * numVars (S.tp lam) : ℕ) : ℝ)) =o[atTop]
      (fun lam => Real.exp (Real.log 2 / 2 * (logLam lam : ℝ))) := by
  let v : ℕ → ℝ := fun lam => logLam lam
  have hθ₀ : 0 ≤ S.theta := zero_le_one.trans hθ
  have hθr : (0 : ℝ) ≤ S.theta := by exact_mod_cast hθ₀
  have hlog := ((Lib.Params.isLittleO_logb_pow_rpow (s := 1) (by norm_num) 2).isBigO.comp_tendsto
    tendsto_logLam)
  have hv : ∀ n, 1 ≤ v n := fun n => by
    change (1 : ℝ) ≤ logLam n
    exact_mod_cast Lib.Params.one_le_logLam n
  have ht : (fun lam => (4 * (S.prm lam).t + 1 : ℝ)) =O[atTop]
      (fun lam => v lam ^ (S.theta : ℝ)) := by
    apply Lib.Params.isBigO_of_eventually_le_mul (C := 9) (by norm_num)
    filter_upwards [] with n
    have hvpos := Real.one_le_rpow (hv n) hθr
    have hn : ((S.prm n).t : ℝ) ≤ v n ^ (S.theta : ℝ) + 1 :=
      (Sanity.Width.t_lt S.alpha S.theta S.delta' n).le
    exact ⟨by positivity, by linarith only [hn, hvpos]⟩
  have hproduct := ht.mul (hV.trans ((isBigO_refl (fun n => v n ^ (S.alpha : ℝ)) atTop).mul hlog))
  have hprod : (fun lam => (((4 * (S.prm lam).t + 1) * numVars (S.tp lam) : ℕ) : ℝ)) =O[atTop]
      fun lam => v lam ^ ((S.theta : ℝ) + (S.alpha : ℝ) + 1) := by
    refine hproduct.congr (fun n => by push_cast; rfl) (fun n => ?_)
    simp only [Function.comp_apply, Real.rpow_one]
    rw [Real.rpow_add (by linarith only [hv n]), Real.rpow_add (by linarith only [hv n]),
      Real.rpow_one, mul_assoc]
  exact hprod.trans_isLittleO ((isLittleO_rpow_exp_pos_mul_atTop _
    (half_pos (Real.log_pos (by norm_num)))).comp_tendsto tendsto_logLam)

private theorem scale_exp_le_dyadic (a z : ℝ) (hz : 0 ≤ z) (ha : Real.log 2 ≤ a) :
    Real.exp (-(a * z)) ≤ (2 : ℝ) ^ (-z) := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  have hh := mul_le_mul_of_nonneg_right ha hz
  linarith only [hh]

private theorem three_quarter_logSquare_bound (S : LevelledSetup) (hθ : 1 ≤ S.theta)
    (hV : (fun lam => (numVars (S.tp lam) : ℝ)) =O[atTop]
      fun lam => (logLam lam : ℝ) ^ (S.alpha : ℝ) * Real.logb 2 (logLam lam : ℝ) ^ 2)
    (hJ : ∀ᶠ lam in atTop, numMonomials (S.tp lam) ≤ (2 : ℕ) ^ logLam lam) :
    ∀ᶠ lam in atTop, keyCycleSamplingError (S.prm lam) lam ≤
      (2 : ℝ) ^ (-(Real.logb 2 (lam : ℝ) ^ 2) / 2) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hover := (ordinary_width_overhead_littleO S hθ hV).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [hover, hJ, tendsto_logLam.eventually_ge_atTop 2, Lib.Params.logLam_bounds,
    Lib.Params.tendsto_logSize.eventually_ge_atTop 0] with n hfield hJn hv hlog hlog₀
  let v : ℝ := logLam n
  let t : ℝ := (S.prm n).t
  have htv : v ≤ t := by
    change (logLam n : ℝ) ≤ ((params S.alpha S.theta S.delta' n).t : ℝ)
    exact_mod_cast Lib.Params.logLam_le_t hθ S.alpha S.delta' n
  have hv₂ : 2 ≤ v := hv
  have hvs : v ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) htv 2
  have hv_sq : 4 ≤ v ^ 2 := by nlinarith only [mul_nonneg (show 0 ≤ v - 2 by linarith) (show 0 ≤ v + 2 by linarith)]
  have hprime : 2 * Real.exp (-8 * v ^ 2) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(v ^ 2) / 2) := by
    have hprimed := scale_exp_le_dyadic 1 (8 * v ^ 2) (by positivity) hlog2
    have hprime' : Real.exp (-8 * v ^ 2) ≤ (2 : ℝ) ^ (-(8 * v ^ 2)) := by
      simpa only [one_mul, neg_mul] using hprimed
    calc
      _ ≤ 2 * (2 : ℝ) ^ (-(8 * v ^ 2)) :=
        mul_le_mul_of_nonneg_left hprime' (by norm_num)
      _ = (2 : ℝ) ^ (1 - 8 * v ^ 2) := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
      _ ≤ (2 : ℝ) ^ (-2 + (-(v ^ 2) / 2)) :=
        Real.rpow_le_rpow_left_iff (by norm_num) |>.2 (by linarith only [hv_sq])
      _ = _ := by rw [Real.rpow_add (by norm_num)]; norm_num
  have hfield' : (((4 * (S.prm n).t + 1) * numVars (S.tp n) : ℕ) : ℝ) ≤
        (1 / 4 : ℝ) * (2 : ℝ) ^ (v ^ 2 / 2) := by
    have hc : 0 ≤ (((4 * (S.prm n).t + 1) * numVars (S.tp n) : ℕ) : ℝ) := by positivity
    rw [Real.norm_of_nonneg hc, Real.norm_of_nonneg (Real.exp_pos _).le] at hfield
    refine hfield.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    have hv_le_sq : v ≤ v ^ 2 := by nlinarith only [hv₂, sq_nonneg (v - 1)]
    have hvlog := mul_le_mul_of_nonneg_left hv_le_sq (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    linarith only [hvlog]
  have hF : (((4 * (S.prm n).t + 1) * numVars (S.tp n) : ℕ) : ℝ) *
        (2 : ℝ) ^ (-(t ^ 2)) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(v ^ 2) / 2) := by
    calc
      _ ≤ ((1 / 4 : ℝ) * (2 : ℝ) ^ (v ^ 2 / 2)) * (2 : ℝ) ^ (-(v ^ 2)) :=
        mul_le_mul hfield' ((Real.rpow_le_rpow_left_iff (by norm_num)).2 (neg_le_neg hvs))
          (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
  have hJr : ((numMonomials (S.tp n) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (v + 1) := by
    have hJr : (numMonomials (S.tp n) : ℝ) ≤ (2 : ℝ) ^ v := by
      rw [show v = (logLam n : ℝ) from rfl, Real.rpow_natCast]
      exact_mod_cast hJn
    have hge : 1 ≤ (2 : ℝ) ^ v := Real.one_le_rpow (by norm_num) (by linarith only [hv₂])
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Nat.cast_add, Nat.cast_one]
    linarith only [hJr, hge]
  have hUnit : ((numMonomials (S.tp n) + 1 : ℕ) : ℝ) * Real.exp (-(2 * t ^ 2)) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-(v ^ 2) / 2) := by
    have he : -(2 * t ^ 2) ≤ -(2 * v ^ 2) := by linarith only [hvs]
    have hUnitDyadic : Real.exp (-(2 * v ^ 2)) ≤ (2 : ℝ) ^ (-(2 * v ^ 2)) := by
      simpa only [one_mul] using scale_exp_le_dyadic 1 (2 * v ^ 2) (by positivity) hlog2
    calc
      _ ≤ (2 : ℝ) ^ (v + 1) * Real.exp (-(2 * v ^ 2)) :=
        mul_le_mul hJr (Real.exp_le_exp.mpr he) (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ (v + 1) * (2 : ℝ) ^ (-(2 * v ^ 2)) :=
        mul_le_mul_of_nonneg_left hUnitDyadic (by positivity)
      _ = (2 : ℝ) ^ (v + 1 - 2 * v ^ 2) := by rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-2 + (-(v ^ 2) / 2)) := by
        apply (Real.rpow_le_rpow_left_iff (by norm_num)).2
        nlinarith only [hv₂, mul_nonneg (show 0 ≤ v - 2 by linarith) (show 0 ≤ v + 1 by linarith)]
      _ = _ := by rw [Real.rpow_add (by norm_num)]; norm_num
  have hsum : keyCycleSamplingError (S.prm n) n ≤ (2 : ℝ) ^ (-(v ^ 2) / 2) := by
    change 2 * Real.exp (-(8 * v ^ 2)) +
      (((4 * (S.prm n).t + 1) * numVars (S.tp n) : ℕ) : ℝ) * (2 : ℝ) ^ (-(t ^ 2)) +
      ((numMonomials (S.tp n) + 1 : ℕ) : ℝ) * Real.exp (-(2 * t ^ 2)) ≤ _
    rw [← neg_mul]
    linarith only [hprime, hF, hUnit, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(v ^ 2) / 2)]
  apply hsum.trans
  apply (Real.rpow_le_rpow_left_iff (by norm_num)).2
  have hsquare : Real.logb 2 (n : ℝ) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hlog₀ hlog.1 2
  linarith only [hsquare]

/-- The sampler error decays faster than every inverse polynomial. -/
theorem cycle_samplingError_eventually_le (ha : Statements.lem_admissible)
    (hp : Statements.lem_param_asymptotics) (S : LevelledSetup) {εD δ εL : ℝ}
    (ht : IsTemplate εD δ εL S.alpha S.theta S.delta') :
    ∀ᶠ lam in atTop, keyCycleSamplingError (S.prm lam) lam ≤
      (2 : ℝ) ^ (-(Real.logb 2 (lam : ℝ) ^ 2) / 2) := by
  obtain ⟨_, _, _, _, _, _, hV, _, _, _, _, _, htests, _⟩ :=
    hp εD δ εL S.alpha S.theta S.delta' ht
  exact three_quarter_logSquare_bound S ht.one_le_theta hV
    (htests.mono fun n h => ((ha S.alpha S.theta S.delta' n).2 h).2.2.1)

/-- A log-square exponent, even with the coefficient one half, gives negligible error. -/
theorem negligible_two_rpow_cycle_logSquare :
    Negligible (fun n : ℕ => Real.toNNReal ((2 : ℝ) ^ (-(Real.logb 2 (n : ℝ) ^ 2) / 2))) := by
  simp only [neg_div]
  apply Lib.Reductions.negligible_rpow_neg_of_eventually_mul_logb_le (by norm_num)
  intro M
  filter_upwards [Lib.Reductions.tendsto_logb_two_nat.eventually_ge_atTop (2 * M),
    Lib.Reductions.tendsto_logb_two_nat.eventually_ge_atTop 0] with n hn hn₀
  have hm := mul_le_mul_of_nonneg_right hn hn₀
  nlinarith only [hm]

end LevelledHE.Lib.FHE

end
