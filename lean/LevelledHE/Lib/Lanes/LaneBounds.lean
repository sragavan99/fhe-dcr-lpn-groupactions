module

public import LevelledHE.Sanity.Params
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Numeric estimates for the lane's phase error and failure probabilities. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

/-- The lane circuit has at least one level. -/
theorem gamma_pos (α θ δ' : ℚ) (lam : ℕ) : 0 < (params α θ δ' lam).Gamma := by
  rw [Sanity.Params.Gamma_eq]
  exact Nat.zero_lt_succ _

private theorem error_bound_of_precision {A B G T : ℕ}
    (h : (G + 1) * Nat.clog 2 A + Nat.clog 2 B + 6 ≤ T) :
    (A : ℝ) ^ (G + 1) * (B : ℝ) / (2 : ℝ) ^ T ≤ 1 / 32 := by
  have hA := Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) A) (G + 1)
  have hB := Nat.le_pow_clog (b := 2) (by decide) B
  have hAB := Nat.mul_le_mul hA hB
  rw [← pow_mul, ← pow_add, mul_comm (Nat.clog 2 A) (G + 1)] at hAB
  have hnum : A ^ (G + 1) * B * 32 ≤ 2 ^ T := by
    calc
      A ^ (G + 1) * B * 32 ≤
          2 ^ ((G + 1) * Nat.clog 2 A + Nat.clog 2 B) * 32 := Nat.mul_le_mul_right _ hAB
      _ = 2 ^ ((G + 1) * Nat.clog 2 A + Nat.clog 2 B + 5) := by
        have h32 : (32 : ℕ) = 2 ^ 5 := by decide
        rw [h32, ← pow_add]
      _ ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) (by omega)
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 32)).2
  rw [one_mul]
  exact_mod_cast hnum

/-- Test (9) supplies the terminal error hypothesis of the slot recurrence. -/
theorem errorBound_gamma_le {α θ δ' : ℚ} {lam : ℕ} (ht : SetupTests α θ δ' lam) :
    errorBound (params α θ δ' lam).toTransitionParams (params α θ δ' lam).Gamma ≤ 1 / 32 := by
  rw [errorBound, Nstar, Nat.cast_pow, Nat.cast_ofNat]
  exact error_bound_of_precision ht.precision

/-- The exponent in the tail bound of a single exact read. -/
theorem read_exponent_le {α θ δ' : ℚ} {lam r : ℕ}
    (hw : 0 < (params α θ δ' lam).w r) (hr : r.Prime) (hodd : r ≠ 2) :
    -2 * (((params α θ δ' lam).W r : ℝ) - ((r : ℝ) - 1) / 2) ^ 2 /
      ((params α θ δ' lam).w r * (r : ℝ) ^ 2) ≤
        -(7 / 10 : ℝ) * (Nat.clog 2 (params α θ δ' lam).Xi : ℝ) := by
  let p := params α θ δ' lam
  let l : ℝ := Nat.clog 2 p.Xi
  let s : ℝ := (7 / 20 : ℝ) * p.w r * l
  let m : ℕ := Nat.ceil (Real.sqrt s)
  have hs : 0 ≤ s := by dsimp [s, l]; positivity
  have hsq : s ≤ (m : ℝ) ^ 2 := by
    calc
      s = (Real.sqrt s) ^ 2 := (Real.sq_sqrt hs).symm
      _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) _
  have hwR : 0 < (p.w r : ℝ) := by exact_mod_cast hw
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr.pos
  have hcenter : (((r - 1) / 2 : ℕ) : ℝ) = ((r : ℝ) - 1) / 2 := by
    have hm := hr.mod_two_eq_one_iff_ne_two.mpr hodd
    have hn : 2 * ((r - 1) / 2) + 1 = r := by omega
    have hnR : 2 * (((r - 1) / 2 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hn
    linarith
  change -2 * ((p.W r : ℝ) - ((r : ℝ) - 1) / 2) ^ 2 / (p.w r * (r : ℝ) ^ 2) ≤ -(7 / 10 : ℝ) * l
  have hW : (p.W r : ℝ) - ((r : ℝ) - 1) / 2 = (r : ℝ) * m := by
    rw [Sanity.Params.W_eq, Nat.cast_add, Nat.cast_mul, ← hcenter, add_sub_cancel_left]
  rw [hW, div_le_iff₀ (by positivity : 0 < (p.w r : ℝ) * (r : ℝ) ^ 2)]
  have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (2 : ℝ) * (r : ℝ) ^ 2 by positivity)
  dsimp only [s] at hmul
  linarith only [hmul]

/-- The exponential union bound over the prescribed maximum number of exact reads. -/
theorem exact_read_budget (α θ δ' : ℚ) (lam : ℕ) {q : ℕ}
    (hq : q ≤ 2 * (params α θ δ' lam).H * (params α θ δ' lam).Kstar *
      (params α θ δ' lam).Rlist.length) :
    (q : ℝ) * (2 * Real.exp (-(7 / 10 : ℝ) *
      (Nat.clog 2 (params α θ δ' lam).Xi : ℝ))) ≤ 1 / 4096 := by
  let p := params α θ δ' lam
  let l := Nat.clog 2 p.Xi
  have hl : p.Xi ≤ 2 ^ l := Nat.le_pow_clog (by decide) _
  have hq' : 4096 * (q : ℝ) * 2 ≤ (2 : ℝ) ^ l := by
    have hQ : 4096 * q * 2 ≤ p.Xi := by
      rw [Sanity.Params.Xi_eq]
      have h := Nat.mul_le_mul_right 8192 hq
      convert h using 1 <;> ring
    exact_mod_cast hQ.trans hl
  have he : (2 : ℝ) ≤ Real.exp (7 / 10) := by
    rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    exact Real.exp_le_exp.mpr (by linarith [Real.log_two_lt_d9])
  have he' : (2 : ℝ) ^ l ≤ Real.exp ((7 / 10 : ℝ) * (l : ℝ)) := by
    rw [mul_comm, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) he _
  change (q : ℝ) * (2 * Real.exp (-(7 / 10 : ℝ) * (l : ℝ))) ≤ 1 / 4096
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc]
  have hfinal := (div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 4096)).2
    (show (q : ℝ) * 2 * 4096 ≤ 1 * Real.exp ((7 / 10 : ℝ) * (l : ℝ)) by
      rw [one_mul]; convert hq'.trans he' using 1; ring)
  exact hfinal

end LevelledHE.Lib.Lanes

end
