module

public import LevelledHE.Defs.Amplifier
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Size

/-! Bounds on the number of amplifier calls and the widths of the counters in those calls. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

theorem ampTrials_le {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (ampTrials γ : ℝ) ≤ 17 * γ⁻¹ := by
  have hinv : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ).2 hγ₁
  have hceil := Nat.ceil_lt_add_one (a := 16 / γ) (by positivity)
  rw [ampTrials, div_eq_mul_inv]
  rw [div_eq_mul_inv] at hceil
  linarith only [hceil, hinv]

theorem ampReps_le {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (ampReps n γ : ℝ) ≤ 600000 * ((n : ℝ) + 1) * γ⁻¹ ^ 3 := by
  have hinv : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ).2 hγ₁
  have htrials : 1 ≤ ampTrials γ := by
    have hpos : 0 < (16 : ℝ) / γ := by positivity
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos)
  set x : ℝ := 64 * ((4 * n + 1 : ℕ) + 1 : ℝ) * (ampTrials γ : ℝ)
  have hx : 1 ≤ x := by
    have ht : (1 : ℝ) ≤ ampTrials γ := by exact_mod_cast htrials
    dsimp [x]
    push_cast
    nlinarith only [ht, Nat.cast_nonneg (α := ℝ) n, mul_nonneg
      (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr ht)]
  have hx_bound : x ≤ 64 * (4 * ((n : ℝ) + 1)) * (17 * γ⁻¹) := by
    dsimp [x]
    push_cast
    gcongr
    · linarith
    · exact ampTrials_le hγ hγ₁
  have hinv_pow : 1 ≤ γ⁻¹ ^ 3 := one_le_pow₀ hinv
  calc
    (ampReps n γ : ℝ) ≤ 128 * γ⁻¹ ^ 2 * Real.log x + 1 := by
      rw [ampReps]
      exact (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.log_nonneg hx))).le
    _ ≤ 128 * γ⁻¹ ^ 2 * (64 * (4 * ((n : ℝ) + 1)) * (17 * γ⁻¹)) + 1 := by
      gcongr
      exact (Real.log_le_self (by linarith only [hx])).trans hx_bound
    _ = 557056 * ((n : ℝ) + 1) * γ⁻¹ ^ 3 + 1 := by ring
    _ ≤ 600000 * ((n : ℝ) + 1) * γ⁻¹ ^ 3 := by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
      have hm : 1 ≤ ((n : ℝ) + 1) * γ⁻¹ ^ 3 := one_le_mul_of_one_le_of_one_le hn hinv_pow
      linarith only [hm]

/-- The reference runs, all the trials' coordinate runs, the trials themselves, and the input
sample count, with allowance for a fixed amount of work before any runs. -/
noncomputable def ampWorkCount (n : ℕ) (γ : ℝ) : ℕ :=
  ampReps n γ * (1 + (4 * n + 1) * ampTrials γ) + ampTrials γ + ampSamples n + 1

/-- A polynomial factor sufficient for all the counts in the amplifier's size bound. -/
noncomputable def ampWorkPolynomial : Polynomial ℕ :=
  Polynomial.C 43000000 * (Polynomial.X + 1) ^ 8

theorem ampWorkCount_le {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (ampWorkCount n γ : ℝ) ≤ ((ampWorkPolynomial.eval n : ℕ) : ℝ) * γ⁻¹ ^ 4 := by
  have hinv : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ).2 hγ₁
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hdT : 1 + (4 * (n : ℝ) + 1) * (ampTrials γ : ℝ) ≤
      70 * ((n : ℝ) + 1) * γ⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left (ampTrials_le hγ hγ₁)
      (show (0 : ℝ) ≤ 4 * (n : ℝ) + 1 by positivity)
    have hnγ : 0 ≤ (n : ℝ) * γ⁻¹ := by positivity
    linarith only [hmul, hnγ, hinv]
  have hcalls : (ampReps n γ : ℝ) * (1 + (4 * (n : ℝ) + 1) * (ampTrials γ : ℝ)) ≤
      42000000 * ((n : ℝ) + 1) ^ 2 * γ⁻¹ ^ 4 := calc
    _ ≤ (600000 * ((n : ℝ) + 1) * γ⁻¹ ^ 3) * (70 * ((n : ℝ) + 1) * γ⁻¹) :=
      mul_le_mul (ampReps_le hγ hγ₁) hdT (by positivity) (by positivity)
    _ = _ := by ring
  set F : ℝ := ((n : ℝ) + 1) ^ 8 * γ⁻¹ ^ 4
  have hF₁ : 1 ≤ F := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) (one_le_pow₀ hinv)
  have hF₂ : ((n : ℝ) + 1) ^ 2 * γ⁻¹ ^ 4 ≤ F :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by decide)) (by positivity)
  have hFγ : γ⁻¹ ≤ F := calc
    γ⁻¹ = 1 * γ⁻¹ ^ 1 := by ring
    _ ≤ F := mul_le_mul (one_le_pow₀ hn) (pow_le_pow_right₀ hinv (by decide))
      (by positivity) (by positivity)
  have hFn : ((n : ℝ) + 1) ^ 8 ≤ F := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hinv)
  have hsample : (ampSamples n : ℝ) ≤ 256 * ((n : ℝ) + 1) ^ 8 := by
    rw [ampSamples]
    push_cast
    rw [mul_pow, show (2 : ℝ) ^ 8 = 256 by norm_num]
    gcongr
    linarith
  rw [mul_assoc] at hcalls
  have hcallF := hcalls.trans (mul_le_mul_of_nonneg_left hF₂ (by norm_num))
  have hsampleF := hsample.trans (mul_le_mul_of_nonneg_left hFn (by norm_num))
  have htrialF := (ampTrials_le hγ hγ₁).trans (mul_le_mul_of_nonneg_left hFγ (by norm_num))
  simp only [ampWorkCount, ampWorkPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  push_cast
  rw [mul_assoc]
  change _ ≤ 43000000 * F
  linarith only [hcallF, hsampleF, htrialF, hF₁]

theorem inv_le_two_pow_of_exp_le {n : ℕ} (hn : 16 ≤ n) {γ : ℝ} (hγ : 0 < γ)
    (h : Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32) ≤ γ / 8) : γ⁻¹ ≤ (2 : ℝ) ^ n := by
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : ((4 * n + 1 : ℕ) : ℝ) / 32 ≤ (n : ℝ) * Real.log 2 := by
    push_cast
    nlinarith only [hn', mul_pos (show (0 : ℝ) < n by linarith only [hn']) (sub_pos.mpr hlog2)]
  have hc : Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32) ≤ γ := by
    exact h.trans (div_le_self hγ.le (by norm_num))
  calc
    γ⁻¹ ≤ (Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) hc
    _ = Real.exp (((4 * n + 1 : ℕ) : ℝ) / 32) := by rw [neg_div, Real.exp_neg, inv_inv]
    _ ≤ Real.exp ((n : ℝ) * Real.log 2) := Real.exp_le_exp.2 hb
    _ = (2 : ℝ) ^ n := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]

theorem size_ampReps_le {n : ℕ} (hn : 16 ≤ n) {γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (h : Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32) ≤ γ / 8) :
    (ampReps n γ).size ≤ 4 * n + 20 := by
  rw [Nat.size_le]
  have hn₂ : ((n : ℝ) + 1) ≤ 2 ^ n := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
  have hmain : (ampReps n γ : ℝ) < (2 : ℝ) ^ (4 * n + 20) := calc
    _ ≤ 600000 * ((n : ℝ) + 1) * γ⁻¹ ^ 3 := ampReps_le hγ hγ₁
    _ ≤ 600000 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ 3 := by
      gcongr
      exact inv_le_two_pow_of_exp_le hn hγ h
    _ = 600000 * (2 : ℝ) ^ (4 * n) := by
      rw [← pow_mul, mul_assoc, ← pow_add]
      congr 2
      omega
    _ < (2 : ℝ) ^ 20 * (2 : ℝ) ^ (4 * n) := by
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = (2 : ℝ) ^ (4 * n + 20) := by rw [← pow_add, add_comm]
  exact_mod_cast hmain

theorem size_ampTrials_le {n : ℕ} (hn : 16 ≤ n) {γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (h : Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32) ≤ γ / 8) :
    (ampTrials γ).size ≤ n + 5 := by
  rw [Nat.size_le]
  have hmain : (ampTrials γ : ℝ) < (2 : ℝ) ^ (n + 5) := calc
    _ ≤ 17 * γ⁻¹ := ampTrials_le hγ hγ₁
    _ ≤ 17 * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left (inv_le_two_pow_of_exp_le hn hγ h) (by norm_num)
    _ < (2 : ℝ) ^ 5 * (2 : ℝ) ^ n :=
      mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = (2 : ℝ) ^ (n + 5) := by rw [← pow_add, add_comm]
  exact_mod_cast hmain

theorem size_ampThreshold_le {n : ℕ} (hn : 16 ≤ n) {γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (h : Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32) ≤ γ / 8) :
    (ampThreshold n γ).size ≤ 4 * n + 20 := by
  refine (Nat.size_le_size ?_).trans (size_ampReps_le hn hγ hγ₁ h)
  rw [ampThreshold]
  apply Nat.floor_le_of_le
  have h1 := mul_le_mul_of_nonneg_left hγ₁ (Nat.cast_nonneg (α := ℝ) (ampReps n γ))
  rw [mul_one] at h1
  exact (div_le_self (by positivity) (by norm_num)).trans h1

end LevelledHE.Lib.AmpSize

end
