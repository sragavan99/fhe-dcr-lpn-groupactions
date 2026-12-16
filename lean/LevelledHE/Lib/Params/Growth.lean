module

public import LevelledHE.Sanity.Width
public import Mathlib.Analysis.Asymptotics.Theta

/-! Logarithmic scales and elementary growth comparisons for the setup parameters. -/

@[expose] public section

namespace LevelledHE.Lib.Params

open Real Filter Asymptotics

/-- The logarithmic scale used in the asymptotic statement. -/
noncomputable def logSize (lam : ℕ) : ℝ := logb 2 lam

/-- The iterated logarithmic scale used in the asymptotic statement. -/
noncomputable def logLogSize (lam : ℕ) : ℝ := logb 2 (logSize lam)

theorem tendsto_logSize : Tendsto logSize atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop

theorem tendsto_logLogSize : Tendsto logLogSize atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_logSize

theorem logb_le_clog (n : ℕ) : logb 2 n ≤ (Nat.clog 2 n : ℝ) := by
  rw [← Real.natCeil_logb_natCast 2 n]
  exact Nat.le_ceil _

theorem clog_le_logb_add_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ logb 2 n + 1 := by
  rw [← Real.natCeil_logb_natCast 2 n]
  exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))).le

theorem logSize_le_logLam (lam : ℕ) (hl : 1 ≤ lam) : logSize lam ≤ (logLam lam : ℝ) := by
  have hl' : (0 : ℝ) < lam := by exact_mod_cast (Nat.zero_lt_of_lt hl : 0 < lam)
  exact (Real.logb_le_logb_of_le (by norm_num) hl' (by exact_mod_cast Nat.le_add_right lam 2)).trans
    (logb_le_clog (lam + 2))

theorem one_le_logLam (lam : ℕ) : 1 ≤ logLam lam :=
  Nat.clog_pos (by decide : 1 < 2) (by omega)

theorem logLam_bounds :
    ∀ᶠ lam in atTop, logSize lam ≤ (logLam lam : ℝ) ∧ (logLam lam : ℝ) ≤ 2 * logSize lam := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_logSize.eventually_ge_atTop 2] with lam hlam hx
  refine ⟨logSize_le_logLam lam (by omega), ?_⟩
  have h := Sanity.Width.logLam_le lam hlam
  change 2 ≤ Real.logb 2 lam at hx
  change (logLam lam : ℝ) ≤ 2 * Real.logb 2 lam
  linarith only [h, hx]

theorem pow_clog_le_two_mul {n : ℕ} (hn : 1 ≤ n) : (2 : ℕ) ^ Nat.clog 2 n ≤ 2 * n := by
  rcases hn.eq_or_lt with rfl | h
  · decide
  · have hpos := Nat.clog_pos (by decide : 1 < 2) h
    calc
      2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
        rw [← pow_succ', show (Nat.clog 2 n).pred + 1 = _ from Nat.succ_pred_eq_of_pos hpos]
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.pow_pred_clog_lt_self 2 h).le

theorem clog_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem clog_add_le_max_add_one (a b : ℕ) :
    Nat.clog 2 (a + b) ≤ max (Nat.clog 2 a) (Nat.clog 2 b) + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ']
  have ha := (Nat.le_pow_clog (by decide : 1 < 2) a).trans <|
    Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left (Nat.clog 2 a) (Nat.clog 2 b))
  have hb := (Nat.le_pow_clog (by decide : 1 < 2) b).trans <|
    Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right (Nat.clog 2 a) (Nat.clog 2 b))
  omega

theorem logb_le_mul_logb_of_le_mul_rpow {x u A s : ℝ}
    (hx : 1 ≤ logb 2 x) (hx₀ : 0 < x) (hA : 1 ≤ A) (hu : 0 < u) (h : u ≤ A * x ^ s) :
    logb 2 u ≤ (logb 2 A + s) * logb 2 x := by
  have hA₀ := zero_lt_one.trans_le hA
  calc
    logb 2 u ≤ logb 2 (A * x ^ s) := Real.logb_le_logb_of_le (by norm_num) hu h
    _ = logb 2 A + s * logb 2 x := by
      rw [Real.logb_mul hA₀.ne' (Real.rpow_pos_of_pos hx₀ _).ne', Real.logb_rpow_eq_mul_logb_of_pos hx₀]
    _ ≤ (logb 2 A + s) * logb 2 x := by
      have := mul_le_mul_of_nonneg_left hx (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hA)
      linarith only [this]

theorem isBigO_of_eventually_le_mul {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᶠ i in l, 0 ≤ f i ∧ f i ≤ C * g i) : f =O[l] g :=
  IsBigO.of_bound C <| h.mono fun i ⟨hf, hfg⟩ => by
    rw [Real.norm_of_nonneg hf]
    exact hfg.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)

theorem isTheta_of_eventually_bounds {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ i in l, 0 ≤ g i ∧ c * g i ≤ f i ∧ f i ≤ C * g i) : f =Θ[l] g := by
  refine ⟨IsBigO.of_bound C (h.mono ?_), IsBigO.of_bound c⁻¹ (h.mono ?_)⟩
  · intro i ⟨hg, hgf, hfg⟩
    rwa [Real.norm_of_nonneg ((mul_nonneg hc.le hg).trans hgf), Real.norm_of_nonneg hg]
  · intro i ⟨hg, hgf, _⟩
    rw [Real.norm_of_nonneg ((mul_nonneg hc.le hg).trans hgf), Real.norm_of_nonneg hg,
      inv_mul_eq_div]
    exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using hgf)

theorem isLittleO_logb_pow_rpow {s : ℝ} (hs : 0 < s) (k : ℕ) :
    (fun x : ℝ => logb 2 x ^ k) =o[atTop] fun x => x ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).const_mul_left ((Real.log 2) ^ k)⁻¹
  calc
    (fun x : ℝ => logb 2 x ^ k) =ᶠ[atTop] fun x => (Real.log 2 ^ k)⁻¹ * Real.log x ^ k :=
      Eventually.of_forall fun x => by
        change (Real.log x / Real.log 2) ^ k = (Real.log 2 ^ k)⁻¹ * Real.log x ^ k
        rw [div_pow, div_eq_mul_inv, mul_comm]
    _ =o[atTop] fun x => x ^ s := by simpa only [Real.rpow_natCast] using h

theorem eventually_mul_logLogSize_pow_lt_rpow {s : ℝ} (hs : 0 < s) (C : ℝ) (k : ℕ) :
    ∀ᶠ lam in atTop, C * logLogSize lam ^ k < logSize lam ^ s := by
  have ho := ((isLittleO_logb_pow_rpow hs k).const_mul_left C).comp_tendsto tendsto_logSize
  filter_upwards [ho.bound (by norm_num : (0 : ℝ) < 1 / 2),
    tendsto_logSize.eventually_gt_atTop 0] with lam h h0
  have hp : 0 < logSize lam ^ s := Real.rpow_pos_of_pos h0 s
  change ‖C * logLogSize lam ^ k‖ ≤ (1 / 2 : ℝ) * ‖logSize lam ^ s‖ at h
  rw [Real.norm_of_nonneg hp.le] at h
  exact (le_abs_self _).trans_lt (h.trans_lt (by linarith only [hp]))

theorem eventually_le_mul_rpow_div_logSize {s c : ℝ} (hs : 1 < s) (hc : 0 < c) (M : ℝ) :
    ∀ᶠ lam in atTop, M ≤ c * logSize lam ^ s / logSize lam := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hs)).comp tendsto_logSize
  filter_upwards [ht.eventually_ge_atTop (M / c), tendsto_logSize.eventually_gt_atTop 0] with lam h h0
  change M / c ≤ logSize lam ^ (s - 1) at h
  rw [Real.rpow_sub_one h0.ne'] at h
  calc
    M ≤ (logSize lam ^ s / logSize lam) * c := (div_le_iff₀ hc).mp h
    _ = c * logSize lam ^ s / logSize lam := by rw [div_mul_eq_mul_div, mul_comm (logSize lam ^ s)]

end LevelledHE.Lib.Params

end
