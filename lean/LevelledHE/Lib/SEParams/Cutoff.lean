module

public import LevelledHE.Lib.SEParams.Canonical

@[expose] public section

namespace LevelledHE.Lib.SEParams

open SE

set_option exponentiation.threshold 1024

/-- Base and step estimates for the polynomial versus dyadic comparisons at the cutoff. -/
private theorem scaled_power_lt_dyadic (d c : ℕ)
    (hstep : (512 + 1) ^ d ≤ 2 * 512 ^ d) (hbase : c * 512 ^ d < 2 ^ (512 - 1))
    (u : ℕ) (hu : 512 ≤ u) : c * u ^ d < 2 ^ (u - 1) := by
  induction u, hu using Nat.le_induction with
  | base => exact hbase
  | succ u hu ih =>
    have hlinear : (u + 1) * 512 ≤ u * (512 + 1) := by omega
    have hpow := Nat.pow_le_pow_left hlinear d
    rw [mul_pow, mul_pow] at hpow
    have hmul : (u + 1) ^ d * 512 ^ d ≤ (2 * u ^ d) * 512 ^ d :=
      hpow.trans (by
        rw [show (2 * u ^ d) * 512 ^ d = u ^ d * (2 * 512 ^ d) by ring]
        exact Nat.mul_le_mul_left _ hstep)
    have hbound := Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide : 0 < 512))
    have hi := Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2)
    have hpow_eq : 2 ^ (u - 1) * 2 = 2 ^ u := by
      rw [← pow_succ, show u - 1 + 1 = u by omega]
    rw [hpow_eq] at hi
    change c * (u + 1) ^ d < 2 ^ u
    calc
      _ ≤ c * (2 * u ^ d) := Nat.mul_le_mul_left c hbound
      _ = (c * u ^ d) * 2 := by ring
      _ < _ := hi

theorem dictionary_cutoff_power (u : ℕ) (hu : 512 ≤ u) :
    2 ^ 88 * u ^ 14 < 2 ^ (u - 1) :=
  scaled_power_lt_dyadic 14 (2 ^ 88) (by norm_num) (by norm_num) u hu

theorem precision_cutoff_power (u : ℕ) (hu : 512 ≤ u) :
    2 ^ 15 * u ^ 4 < 2 ^ (u - 1) :=
  scaled_power_lt_dyadic 4 (2 ^ 15) (by norm_num) (by norm_num) u hu

/-- At the cutoff, the input scale exceeds the small linear bounds in its binary log. -/
theorem cutoff_scale_bounds (v : ℕ) (hv : 2 ^ 512 ≤ v) :
    let u := Nat.clog 2 v
    512 ≤ u ∧ v ≤ 2 ^ u ∧ 2 ^ (u - 1) < v ∧ 16 * u + 1 ≤ v := by
  let u := Nat.clog 2 v
  have hu : 512 ≤ u := by
    have hm := Nat.clog_mono_right 2 hv
    rwa [Nat.clog_pow _ _ (by decide)] at hm
  have hv1 : 1 < v := (by norm_num : 1 < 2 ^ (512 : ℕ)).trans_le hv
  have hbelow := Nat.pow_pred_clog_lt_self 2 hv1
  have h16 (s : ℕ) (hs : 9 ≤ s) : 16 * s + 1 ≤ 2 ^ (s - 1) := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ s hs ih =>
      change 16 * (s + 1) + 1 ≤ 2 ^ s
      rw [← show s - 1 + 1 = s by omega, pow_succ]
      omega
  exact ⟨hu, Nat.le_pow_clog (by decide) _, hbelow, (h16 u (by omega)).trans hbelow.le⟩

end LevelledHE.Lib.SEParams

end
