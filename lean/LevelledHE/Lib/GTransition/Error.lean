module

public import LevelledHE.Defs.G.TransitionLaws
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace LevelledHE.Lib.GTransition

open LevelledHE.G

private theorem pow_two_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  calc
    _ ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    _ = _ := by rw [← Real.exp_natCast_mul, mul_one]

private theorem exp_neg_nat_le (n : ℕ) : Real.exp (-(n : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ (Real.exp_pos _) (by positivity : 0 < (2 : ℝ) ^ n)).2 (pow_two_le_exp n)

/-- The error of the score reconstruction is no larger than the per-call action allowance. -/
theorem trialLabelError_le_actionError (b : ℕ) : trialLabelError b ≤ actionError b := by
  let x := (b : ℝ) + 1
  let t := 128 * x ^ 2
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hg : 4 * x ≤ Real.exp (t - (b : ℝ) ^ 2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    dsimp only [t, x]
    nlinarith only [hb, sq_nonneg (b : ℝ)]
  unfold trialLabelError actionError
  change 4 * x * Real.exp (-128 * x ^ 2) ≤ _
  rw [show -128 * x ^ 2 = -t by dsimp only [t]; ring]
  calc
    _ ≤ Real.exp (t - (b : ℝ) ^ 2) * Real.exp (-t) := mul_le_mul_of_nonneg_right hg (Real.exp_nonneg _)
    _ = Real.exp (-(b : ℝ) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      have h := exp_neg_nat_le (b ^ 2)
      rw [Nat.cast_pow] at h
      exact h

private theorem termCap_error (J v : ℕ) (hJ : J ≤ 2 ^ v) :
    (J : ℝ) * Real.exp (-64 * ((v : ℝ) ^ 2 + 1)) ≤ 1 / (2 : ℝ) ^ 10 := by
  have hj : (J : ℝ) ≤ (2 : ℝ) ^ v := by exact_mod_cast hJ
  calc
    _ ≤ Real.exp (v : ℝ) * Real.exp (-64 * ((v : ℝ) ^ 2 + 1)) := by
      exact mul_le_mul_of_nonneg_right (hj.trans (pow_two_le_exp v)) (Real.exp_nonneg _)
    _ ≤ Real.exp (-(10 : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg ((v : ℝ) - 1)]
    _ ≤ _ := by simpa only [Nat.cast_ofNat] using exp_neg_nat_le 10

/-- The cap has room for fewer than `2^(2b)` calls under the Phase parameter inequalities. -/
theorem phaseTrialCap_le_power (b J v : ℕ) (hv : 2 ≤ v) (hJ : J ≤ 2 ^ v) (hb : v ^ 4 + 8 ≤ b) :
    phaseTrialCap J v ≤ 2 ^ (2 * b) := by
  have hSq : v ^ 2 + 1 ≤ 2 ^ (2 * v) := by
    have h := Nat.lt_two_pow_self (n := v)
    calc
      _ ≤ (v + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ v) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by rw [← pow_mul, mul_comm v 2]
  have hV : 8 * v ≤ v ^ 4 := by
    have h3 : 8 ≤ v ^ 3 := Nat.pow_le_pow_left hv 3
    simpa only [pow_succ, Nat.reducePow] using Nat.mul_le_mul_right v h3
  have hExp : 21 + 4 * v ≤ 2 * b := by omega
  calc
    _ ≤ 2 ^ 21 * (2 ^ v) ^ 2 * 2 ^ (2 * v) := by
      unfold phaseTrialCap
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hJ _)) hSq
    _ = 2 ^ (21 + 4 * v) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp

/-- The exact-trial error plus the coherent-action allowance is at most `0.005`. -/
theorem phase_totalError_le (b J v : ℕ) (hv : 2 ≤ v) (hJ : J ≤ 2 ^ v) (hb : v ^ 4 + 8 ≤ b) :
    phaseExactError b J v + (phaseTrialCap J v : ℝ) * actionError b ≤ 1 / 200 := by
  have hlarge : 24 ≤ b := by
    have hv4 : 16 ≤ v ^ 4 := Nat.pow_le_pow_left hv 4
    omega
  have hExp : 2 * b + 10 ≤ b ^ 2 := by nlinarith
  have hCap : (phaseTrialCap J v : ℝ) ≤ (2 : ℝ) ^ (2 * b) := by
    exact_mod_cast phaseTrialCap_le_power b J v hv hJ hb
  have hMo : (phaseTrialCap J v : ℝ) * actionError b ≤ 1 / (2 : ℝ) ^ 10 := by
    rw [actionError, mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    calc
      _ ≤ (2 : ℝ) ^ (2 * b) * (2 : ℝ) ^ 10 := mul_le_mul_of_nonneg_right hCap (by positivity)
      _ = _ := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hExp
  have hmain : (phaseTrialCap J v : ℝ) * trialLabelError b ≤ 1 / (2 : ℝ) ^ 10 :=
    (mul_le_mul_of_nonneg_left (trialLabelError_le_actionError b) (Nat.cast_nonneg _)).trans hMo
  unfold phaseExactError
  rw [mul_add]
  have hterm := termCap_error J v hJ
  simp only [show (2 : ℝ) ^ 10 = 1024 by norm_num] at hMo hmain hterm
  linarith only [hMo, hmain, hterm]

end LevelledHE.Lib.GTransition

end
