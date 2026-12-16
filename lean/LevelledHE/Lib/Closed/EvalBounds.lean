module

public import LevelledHE.Defs.Closed
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Numerical bounds for the closed evaluator's lane counts. -/

@[expose] public section

namespace LevelledHE.Lib.Closed

private theorem closed_log_two_le_one : Real.log 2 ≤ 1 := by
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)

private theorem closed_zero_le_logb (lam : ℕ) : 0 ≤ Real.logb 2 (lam : ℝ) := by
  cases lam with
  | zero => simp
  | succ lam => exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_pos lam)

private theorem closed_logb_le_logLam (lam : ℕ) : Real.logb 2 (lam : ℝ) ≤ (logLam lam : ℝ) := by
  by_cases hz : lam = 0
  · subst lam
    simp
  have hl : 0 < (lam : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  rw [Real.logb_le_iff_le_rpow (by norm_num) hl, Real.rpow_natCast]
  exact_mod_cast (show lam ≤ 2 ^ logLam lam from
    (Nat.le_add_right lam 2).trans (Nat.le_pow_clog (by norm_num) _))

/-- With the logarithmic internal lane index, the failure bound holds for every gate count. -/
theorem closedEvalBound_le_closedError (S : LevelledSetup) (lam σ : ℕ) :
    closedEvalBound lam (S.prm lam).nu σ ≤ closedError lam := by
  let l := closedLaneIndex σ
  let v : ℝ := logLam lam
  let ν : ℕ := (S.prm lam).nu
  have hcount : ((σ - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ l := by
    have h : σ - 1 ≤ 2 ^ l :=
      (Nat.sub_le _ _).trans ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _))
    exact_mod_cast h
  have hνL : (4096 : ℝ) * (l + v ^ 2 + 1) ≤ nuL lam l := by
    have h : 4096 * (l + logLam lam ^ 2 + 1) ≤ nuL lam l := Nat.le_pow_clog (by decide) _
    have h' := Nat.cast_le (α := ℝ).mpr h
    push_cast at h'
    exact h'
  have hν : (4096 : ℝ) * (v ^ 2 + 1) ≤ ν := by
    have h : 4096 * (logLam lam ^ 2 + 1) ≤ ν := Nat.le_pow_clog (by decide) _
    have h' := Nat.cast_le (α := ℝ).mpr h
    push_cast at h'
    exact h'
  have hl : Real.log 2 * (l : ℝ) ≤ l := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right closed_log_two_le_one (Nat.cast_nonneg l)
  have hinternal : (2 : ℝ) ^ l * Real.exp (-(nuL lam l : ℝ) / 38) ≤ Real.exp (-(v ^ 2 + 1)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hνL, hl, sq_nonneg v, Nat.cast_nonneg (α := ℝ) l]
  have houtput : Real.exp (-(ν : ℝ) / 38) ≤ Real.exp (-(v ^ 2 + 1)) :=
    Real.exp_le_exp.mpr (by linarith only [hν, sq_nonneg v])
  have hsq : Real.logb 2 (lam : ℝ) ^ 2 ≤ v ^ 2 :=
    pow_le_pow_left₀ (closed_zero_le_logb lam) (closed_logb_le_logLam lam) 2
  calc
    closedEvalBound lam ν σ ≤ Real.exp (-(v ^ 2 + 1)) + Real.exp (-(v ^ 2 + 1)) := by
      refine add_le_add ?_ houtput
      exact (mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le).trans hinternal
    _ = Real.exp (Real.log 2 + -(v ^ 2 + 1)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
      ring
    _ ≤ closedError lam := by
      rw [closedError, Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right closed_log_two_le_one
        (sq_nonneg (Real.logb 2 (lam : ℝ)))
      linarith only [h, hsq, closed_log_two_le_one]

end LevelledHE.Lib.Closed

end
