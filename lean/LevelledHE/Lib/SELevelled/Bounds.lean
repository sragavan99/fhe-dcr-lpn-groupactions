module

public import LevelledHE.Defs.SE.LevelledScheme
public import LevelledHE.Lib.Params.Growth
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open LevelledHE.SE

theorem nu_pow (lam : ℕ) : ∃ j, (SE.params lam).nu = 2 ^ j :=
  ⟨_, rfl⟩

theorem nu_pos (lam : ℕ) : 0 < (SE.params lam).nu := by
  obtain ⟨j, hj⟩ := nu_pow lam
  rw [hj]
  positivity

theorem nu_ge (lam : ℕ) : 4096 * ((SE.params lam).v ^ 2 + 1) ≤ (SE.params lam).nu :=
  Nat.le_pow_clog (by decide) _

theorem nuL_ge (lam L : ℕ) : 4096 * (L + (SE.params lam).v ^ 2 + 1) ≤ LevelledHE.nuL lam L :=
  Nat.le_pow_clog (by decide) _

private theorem pow_clog_lt_two_mul (a : ℕ) (ha : 1 < a) : 2 ^ Nat.clog 2 a < 2 * a := by
  have h := Nat.clog_pos (by decide : 1 < 2) ha
  rw [← Nat.succ_pred_eq_of_pos h, pow_succ']
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self 2 ha) (by decide)

theorem raw_width_lt (lam : ℕ) :
    8 * (SE.params lam).t * (SE.params lam).nu < 2 ^ 17 * (SE.params lam).v ^ 6 := by
  let v := (SE.params lam).v
  have hv : 1 ≤ v := Params.one_le_logLam lam
  have hv₂ : 1 ≤ v ^ 2 := Nat.one_le_pow _ _ hv
  have ht : 0 < (SE.params lam).t := by
    change 0 < v ^ 4
    exact Nat.pow_pos (by omega)
  have hnu : (SE.params lam).nu < 2 * (4096 * (v ^ 2 + 1)) :=
    pow_clog_lt_two_mul _ (by omega)
  calc
    _ < 8 * (SE.params lam).t * (2 * (4096 * (v ^ 2 + 1))) :=
      Nat.mul_lt_mul_of_pos_left hnu (by positivity)
    _ ≤ 2 ^ 17 * v ^ 6 := by
      change 8 * v ^ 4 * (2 * (4096 * (v ^ 2 + 1))) ≤ 2 ^ 17 * v ^ 6
      calc
        _ ≤ 8 * v ^ 4 * (2 * (4096 * (v ^ 2 + v ^ 2))) := by gcongr
        _ = _ := by ring

theorem width_one : SE.levelledCiphertextWidth 1 = 1 := by
  have hf : ¬ SE.SetupTests 1 := fun h =>
    (by decide +kernel : ¬ 64 ≤ (SE.params 1).t) h.t_ge
  simp only [SE.levelledCiphertextWidth, SE.paramsTestsPass, decide_eq_false hf, Bool.false_eq_true, ite_false]

/-- The canonical ceiling log is at most twice the binary log in the headline's regime.
This uses Part I's `Sanity.Width.logLam_le`, with the first two parameters checked separately. -/
theorem scale_le_twice_logb (lam : ℕ) (h : 2 ≤ lam) :
    ((SE.params lam).v : ℝ) ≤ 2 * Real.logb 2 lam := by
  have hlog (k : ℕ) (hk : 0 < k) (hkl : k ≤ lam) :
      Real.logb 2 k ≤ Real.logb 2 lam :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hk) (by exact_mod_cast hkl)
  by_cases hl : 4 ≤ lam
  · have hlo := hlog 4 (by decide) hl
    have h4 : Real.logb 2 4 = 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]; norm_num
    simp only [Nat.cast_ofNat, h4] at hlo
    change (logLam lam : ℝ) ≤ _
    linarith only [Sanity.Width.logLam_le lam h, hlo]
  · interval_cases lam
    · change ((Nat.clog 2 (2 + 2) : ℕ) : ℝ) ≤ 2 * Real.logb 2 2
      rw [show Nat.clog 2 (2 + 2) = 2 by decide +kernel]
      norm_num [Real.logb_self_eq_one]
    · change ((Nat.clog 2 (3 + 2) : ℕ) : ℝ) ≤ 2 * Real.logb 2 3
      rw [show Nat.clog 2 (3 + 2) = 3 by decide +kernel]
      have hpow : Real.logb 2 (2 ^ (3 : ℕ)) ≤ Real.logb 2 (3 ^ (2 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
        mul_one, Nat.cast_ofNat] using hpow

/-- The raw width bound, monotonicity of the sixth power, and the one-bit clear branch
give the common width estimate of the levelled and closed headlines. -/
theorem width_le (lam : ℕ) (h : 2 ≤ lam) :
    (SE.levelledCiphertextWidth lam : ℝ) ≤ (2 : ℝ) ^ 23 * Real.logb 2 lam ^ 6 := by
  have hv := scale_le_twice_logb lam h
  have ht : 1 ≤ Real.logb 2 lam := by
    have hh := Real.logb_le_logb_of_le (b := 2) (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ lam by exact_mod_cast h)
    rwa [Real.logb_self_eq_one (by norm_num)] at hh
  unfold SE.levelledCiphertextWidth
  split
  · calc
      _ ≤ (2 : ℝ) ^ 17 * ((SE.params lam).v : ℝ) ^ 6 := by
        exact_mod_cast (raw_width_lt lam).le
      _ ≤ (2 : ℝ) ^ 17 * (2 * Real.logb 2 lam) ^ 6 := by gcongr
      _ = _ := by ring
  · have h6 : 1 ≤ Real.logb 2 lam ^ 6 := one_le_pow₀ ht
    norm_num
    linarith only [h6]

/-- The two vote terms absorb the internal cone count and leave the stated levelled
error. This follows Part I's `Lib.Correct.dummy_add_lanes_le` for the SE counts. -/
theorem vote_bound (lam L : ℕ) :
    (2 : ℝ) ^ L * Real.exp (-(LevelledHE.nuL lam L : ℝ) / 50) +
      Real.exp (-((SE.params lam).nu : ℝ) / 4) ≤ Real.exp (-81 * ((SE.params lam).v : ℝ) ^ 2) := by
  let v : ℝ := (SE.params lam).v
  have hl : (4096 : ℝ) * (L + v ^ 2 + 1) ≤ LevelledHE.nuL lam L := by
    have h := (Nat.cast_le (α := ℝ)).2 (nuL_ge lam L)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have hn : (4096 : ℝ) * (v ^ 2 + 1) ≤ (SE.params lam).nu := by
    have h := (Nat.cast_le (α := ℝ)).2 (nu_ge lam)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have hlog : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  have hL : Real.log 2 * (L : ℝ) ≤ L := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg L)
  have h₁ : (2 : ℝ) ^ L * Real.exp (-(LevelledHE.nuL lam L : ℝ) / 50) ≤
      Real.exp (-81 * v ^ 2 - 1) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [hL, hl, sq_nonneg v, Nat.cast_nonneg (α := ℝ) L])
  have h₂ : Real.exp (-((SE.params lam).nu : ℝ) / 4) ≤ Real.exp (-81 * v ^ 2 - 1) :=
    Real.exp_le_exp.mpr (by nlinarith only [hn, sq_nonneg v])
  have half : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9])
  calc
    _ ≤ Real.exp (-81 * v ^ 2 - 1) + Real.exp (-81 * v ^ 2 - 1) := add_le_add h₁ h₂
    _ = 2 * Real.exp (-81 * v ^ 2) * Real.exp (-1) := by rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := by
      change 2 * Real.exp (-81 * v ^ 2) * Real.exp (-1) ≤ Real.exp (-81 * v ^ 2)
      have h := mul_le_mul_of_nonneg_left half (by positivity : 0 ≤ 2 * Real.exp (-81 * v ^ 2))
      linarith only [h]

end LevelledHE.Lib.SELevelled

end
