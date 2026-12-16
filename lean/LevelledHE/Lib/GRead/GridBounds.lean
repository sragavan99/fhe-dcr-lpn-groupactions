module

public import LevelledHE.Lib.GRead.PrimeGrid
public import LevelledHE.Lib.GRead.Dictionary
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace LevelledHE.Lib.GRead

open G

theorem grid_j_pos (p : Grid) (hb : 1 ≤ p.b) : 0 < p.j :=
  (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using Nat.succ_lt_succ hb)

theorem grid_j_le (p : Grid) : p.j ≤ p.b :=
  Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)

theorem uBits_eq_clog (p : Grid) : p.uBits = Nat.clog 4 (2 ^ 24 * p.r) := by
  unfold Grid.uBits
  exact (Nat.clog_pow_left 2 2 _).symm

theorem grid_uBits_pos (p : Grid) (hb : 1 ≤ p.b) : 0 < p.uBits := by
  rw [uBits_eq_clog, Nat.lt_clog_iff_pow_lt (by decide)]
  have h := grid_r_pos p hb
  norm_num
  omega

theorem lower_grid_U (p : Grid) : 4096 * Real.sqrt p.r ≤ (p.U : ℝ) := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  have h : 2 ^ 24 * p.r ≤ p.U ^ 2 := by
    have he : p.U ^ 2 = 4 ^ p.uBits := by
      rw [Grid.U, ← pow_mul, mul_comm p.uBits 2, pow_mul]
      rfl
    rw [he, uBits_eq_clog]
    exact Nat.le_pow_clog (by decide) _
  exact_mod_cast h

theorem upper_grid_U (p : Grid) (hb : 1 ≤ p.b) :
    (p.U : ℝ) < 8192 * Real.sqrt p.r := by
  rw [← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  have hpow : 4 ^ (p.uBits - 1) < 2 ^ 24 * p.r := by
    rw [← Nat.lt_clog_iff_pow_lt (by decide), ← uBits_eq_clog]
    have := grid_uBits_pos p hb
    omega
  have hpow' := Nat.mul_lt_mul_of_pos_left hpow (show 0 < 4 by decide)
  have hs : p.uBits - 1 + 1 = p.uBits := by
    have := grid_uBits_pos p hb
    omega
  rw [← pow_succ', hs] at hpow'
  have h : p.U ^ 2 < 8192 ^ 2 * p.r := by
    change (2 ^ p.uBits) ^ 2 < _
    rw [← pow_mul, mul_comm p.uBits 2, pow_mul]
    convert hpow' using 1
    ring
  exact_mod_cast h

theorem grid_sampling_error (p : Grid) (hb : 24 ≤ p.b) :
    (p.primes.sum : ℝ) / (2 : ℝ) ^ (p.b ^ 2) ≤ 1 / 1000 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hr := grid_r_le p
  have hj := grid_j_le p
  have hr' : p.r ≤ 2 * p.b := by omega
  have hb' := Nat.le_of_lt (Nat.lt_two_pow_self (n := p.b))
  have hpow : 18 + 3 * p.b ≤ p.b ^ 2 := by nlinarith
  have h : p.primes.sum * 1000 ≤ 2 ^ (p.b ^ 2) := calc
    p.primes.sum * 1000 ≤ (32 * (2 * p.b) ^ 3) * 1000 := by
      gcongr
      exact (grid_primes_sum_le p (by omega)).trans (by gcongr)
    _ = (256 * p.b ^ 3) * 1000 := by ring
    _ ≤ (256 * (2 ^ p.b) ^ 3) * 1024 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb' _)) (by decide)
    _ = 2 ^ (18 + 3 * p.b) := by rw [← pow_mul, mul_comm p.b 3, pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hpow
  simpa only [one_mul] using (show (p.primes.sum : ℝ) * 1000 ≤ (2 : ℝ) ^ (p.b ^ 2) by
    exact_mod_cast h)

end LevelledHE.Lib.GRead

end
