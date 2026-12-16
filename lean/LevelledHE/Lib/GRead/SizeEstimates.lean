module

public import LevelledHE.Lib.GRead.GridBounds
public import LevelledHE.Lib.Params.AsymptoticScale

@[expose] public section

namespace LevelledHE.Lib.GRead

open G

private theorem grid_r_le_j (p : Grid) (hj : 1 ≤ p.j) : (p.r : ℝ) ≤ 15 * (p.j : ℝ) := by
  exact_mod_cast (show p.r ≤ 15 * p.j by have := grid_r_le p; omega)

private theorem grid_lastPrime_le_j_sq (p : Grid) (hb : 1 ≤ p.b) :
    (p.lastPrime : ℝ) ≤ 8192 * (p.j : ℝ) ^ 2 := by
  have h := grid_r_le_j p (grid_j_pos p hb)
  calc
    (p.lastPrime : ℝ) ≤ 32 * (p.r : ℝ) ^ 2 := by exact_mod_cast grid_lastPrime_le p hb
    _ ≤ 32 * (15 * (p.j : ℝ)) ^ 2 := by gcongr
    _ ≤ _ := by
      nlinarith only [sq_nonneg (p.j : ℝ)]

private theorem grid_U_le_j_sqrt (p : Grid) (hb : 1 ≤ p.b) :
    (p.U : ℝ) ≤ 32768 * Real.sqrt p.j := by
  have hr := grid_r_le_j p (grid_j_pos p hb)
  have hs : Real.sqrt p.r ≤ 4 * Real.sqrt p.j := by
    have h : (p.r : ℝ) ≤ 16 * (p.j : ℝ) := hr.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    have he : Real.sqrt (16 * (p.j : ℝ)) = 4 * Real.sqrt p.j := by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [← he]
    exact Real.sqrt_le_sqrt h
  exact (upper_grid_U p hb).le.trans (by linarith only [hs])

theorem logb_nat_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ Real.logb 2 n :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)

theorem logb_nat_le (n : ℕ) : Real.logb 2 n ≤ n :=
  (Params.logb_le_clog n).trans (by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_two_pow_self (n := n))))

theorem one_le_logb_nat {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.logb 2 n := by
  simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
    Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (show (0 : ℝ) < 2 by norm_num)
      (show (2 : ℝ) ≤ n by exact_mod_cast hn)

private theorem logb_le_of_le_mul_pow {x j : ℝ} (hx : 0 < x) (hj : 2 ≤ j) (a k : ℕ)
    (h : x ≤ 2 ^ a * j ^ k) :
    Real.logb 2 x ≤ (a + k : ℕ) * Real.logb 2 j := by
  have hjpos : 0 < j := by linarith
  have hlog : 1 ≤ Real.logb 2 j := by
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (show (0 : ℝ) < 2 by norm_num) hj
  calc
    Real.logb 2 x ≤ Real.logb 2 (2 ^ a * j ^ k) :=
      Real.logb_le_logb_of_le (by norm_num) hx h
    _ = a + k * Real.logb 2 j := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
    _ ≤ (a + k : ℕ) * Real.logb 2 j := by push_cast; nlinarith only [hlog, mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sub_nonneg.mpr hlog)]

theorem grid_log_b_le_j (p : Grid) (hb : 1 ≤ p.b) : Real.logb 2 p.b ≤ p.j := by
  exact (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hb) (by
    exact_mod_cast Nat.le_succ p.b)).trans (Params.logb_le_clog (p.b + 1))

private theorem grid_U_le_j (p : Grid) (hb : 1 ≤ p.b) : (p.U : ℝ) ≤ 32768 * (p.j : ℝ) := by
  have hj : (1 : ℝ) ≤ p.j := by exact_mod_cast grid_j_pos p hb
  exact (grid_U_le_j_sqrt p hb).trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_left (Nat.cast_nonneg _)).mpr (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.j) (sub_nonneg.mpr hj)])) (by norm_num))

theorem grid_log_U_le (p : Grid) (hb : 1 ≤ p.b) (hj : 2 ≤ p.j) :
    Real.logb 2 p.U ≤ 16 * Real.logb 2 p.j := by
  have hu : (0 : ℝ) < p.U := by
    exact_mod_cast (Nat.two_pow_pos p.uBits)
  have h := logb_le_of_le_mul_pow hu (show (2 : ℝ) ≤ p.j by exact_mod_cast hj) 15 1
    (by norm_num; exact grid_U_le_j p hb)
  exact h

theorem grid_W_le (p : Grid) (hb : 1 ≤ p.b) (hj : 2 ≤ p.j) :
    (p.W : ℝ) ≤ 96480 * (p.j : ℝ) * Real.logb 2 p.j := by
  have hu : Real.logb 2 p.U = p.uBits := by
    simp [Grid.U, Real.logb_pow, Real.logb_self_eq_one]
  have hu' : (p.uBits : ℝ) ≤ 16 * Real.logb 2 p.j := hu ▸ grid_log_U_le p hb hj
  calc
    (p.W : ℝ) = 2 * 201 * p.r * p.uBits := by push_cast [Grid.W, Grid.c]; norm_num
    _ ≤ 2 * 201 * (15 * (p.j : ℝ)) * (16 * Real.logb 2 p.j) := by
      gcongr
      · exact grid_r_le_j p (by omega)
    _ = _ := by ring

private theorem grid_log_E_add_one_le (p : Grid) (hb : 1 ≤ p.b) (hj : 2 ≤ p.j) :
    Real.logb 2 (p.E + 1 : ℕ) ≤ 26 * Real.logb 2 p.j := by
  have hW : (p.W : ℝ) ≤ 96480 * (p.j : ℝ) ^ 2 := calc
    _ ≤ 96480 * (p.j : ℝ) * Real.logb 2 p.j := grid_W_le p hb hj
    _ ≤ _ := by rw [pow_two, ← mul_assoc]; gcongr; exact logb_nat_le p.j
  have hcl : (Nat.clog 2 (p.c * p.U + 1) : ℝ) ≤ 201 * (32768 * (p.j : ℝ)) + 1 := by
    refine le_trans (show (Nat.clog 2 (p.c * p.U + 1) : ℝ) ≤ (p.c * p.U + 1 : ℕ) by
      exact_mod_cast Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)) ?_
    push_cast [Grid.c]
    gcongr
    exact grid_U_le_j p hb
  have hjs : (p.j : ℝ) ≤ (p.j : ℝ) ^ 2 := by
    have h₁ : (1 : ℝ) ≤ p.j := by exact_mod_cast (show 1 ≤ p.j by omega)
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.j) (sub_nonneg.mpr h₁)]
  have hE : ((p.E + 1 : ℕ) : ℝ) ≤ 2 ^ (24 : ℕ) * (p.j : ℝ) ^ (2 : ℕ) := by
    push_cast [Grid.E]
    have h₂ : (1 : ℝ) ≤ (p.j : ℝ) ^ 2 := by
      have h₁ : (1 : ℝ) ≤ p.j := by exact_mod_cast (show 1 ≤ p.j by omega)
      exact h₁.trans hjs
    nlinarith only [hW, hcl, hjs, h₂]
  exact logb_le_of_le_mul_pow (by positivity) (by exact_mod_cast hj) 24 2 hE

private theorem grid_log_H_le (p : Grid) (hb : 1 ≤ p.b) (hj : 2 ≤ p.j) :
    Real.logb 2 (1 + 2 * p.lastPrime * p.j : ℕ) ≤ 18 * Real.logb 2 p.j := by
  have h : ((1 + 2 * p.lastPrime * p.j : ℕ) : ℝ) ≤ 2 ^ (15 : ℕ) * (p.j : ℝ) ^ (3 : ℕ) := by
    push_cast
    have hm := mul_le_mul_of_nonneg_right (grid_lastPrime_le_j_sq p hb) (Nat.cast_nonneg (α := ℝ) p.j)
    have hp : (1 : ℝ) ≤ (p.j : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ p.j by omega))
    nlinarith only [hm, hp]
  exact logb_le_of_le_mul_pow (by positivity) (by exact_mod_cast hj) 15 3 h

theorem grid_kappa_le_g (p : Grid) (hb : 1 ≤ p.b) : p.kappa (p.c * p.U) ≤ p.g := by
  have hT : 0 < p.c * p.U := Nat.mul_pos (by simp [Grid.c]) (Nat.two_pow_pos _)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  rw [Grid.g, hn, Grid.degree, Grid.kappa, Nat.succ_sub_one]
  have hP := (grid_lastPrime_prime p hb).pos
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.le_mul_of_pos_left (p.E + 1 + p.degree n * p.j) (Nat.mul_pos (by decide) hP)

theorem grid_g_pos (p : Grid) (hb : 1 ≤ p.b) : 0 < p.g :=
  (show 0 < p.kappa (p.c * p.U) by unfold Grid.kappa; omega).trans_le (grid_kappa_le_g p hb)

theorem grid_jg_pos (p : Grid) (hb : 1 ≤ p.b) : 0 < p.j * p.g :=
  Nat.mul_pos (grid_j_pos p hb) (grid_g_pos p hb)

theorem grid_log_jg_le (p : Grid) (hb : 1 ≤ p.b) (hj : 2 ≤ p.j) :
    Real.logb 2 (p.j * p.g : ℕ) ≤ 120000000 * Real.sqrt p.j * Real.logb 2 p.j := by
  let H := 1 + 2 * p.lastPrime * p.j
  have hjg : (0 : ℝ) < (p.j * p.g : ℕ) := by exact_mod_cast grid_jg_pos p hb
  have hjg' : (p.j * p.g : ℕ) ≤ (p.E + 1) * H ^ (p.c * p.U) := by
    exact Nat.le.intro (degree_closed_form p _)
  have hlog : 0 ≤ Real.logb 2 p.j := logb_nat_nonneg (by omega)
  have hs : 1 ≤ Real.sqrt p.j := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ p.j by exact_mod_cast (show 1 ≤ p.j by omega))
  have hU := grid_U_le_j_sqrt p hb
  calc
    Real.logb 2 (p.j * p.g : ℕ) ≤ Real.logb 2 (((p.E + 1) * H ^ (p.c * p.U) : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hjg (by exact_mod_cast hjg')
    _ = Real.logb 2 (p.E + 1 : ℕ) + (p.c * p.U : ℕ) * Real.logb 2 H := by
      push_cast
      rw [Real.logb_mul (by positivity) (by dsimp [H]; positivity), Real.logb_pow]
      push_cast
      rfl
    _ ≤ 26 * Real.logb 2 p.j + (201 * (32768 * Real.sqrt p.j)) * (18 * Real.logb 2 p.j) := by
      have hH := grid_log_H_le p hb hj
      apply add_le_add (grid_log_E_add_one_le p hb hj)
      push_cast [Grid.c]
      have hHnon : 0 ≤ Real.logb 2 H := logb_nat_nonneg (by dsimp [H]; omega)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hU (by norm_num)) hH hHnon (by positivity)
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_right hs hlog
      nlinarith only [hm, mul_nonneg (Real.sqrt_nonneg p.j) hlog]

theorem grid_log_lastPrime_le (p : Grid) (hb : 1 ≤ p.b) (hj : 2 ≤ p.j) :
    Real.logb 2 p.lastPrime ≤ 15 * Real.logb 2 p.j := by
  have hP' : (0 : ℝ) < p.lastPrime := by
    exact_mod_cast (grid_lastPrime_prime p hb).pos
  exact logb_le_of_le_mul_pow hP' (show (2 : ℝ) ≤ p.j by exact_mod_cast hj) 13 2
    (by norm_num; exact grid_lastPrime_le_j_sq p hb)

theorem grid_log_Q_le (p : Grid) (hb : 1 ≤ p.b) (hj : 2 ≤ p.j) :
    Real.logb 2 p.Q ≤ 30 * (p.j : ℝ) := by
  have hQ : (0 : ℝ) < p.Q := by
    exact_mod_cast (Nat.mul_pos (by decide : 0 < 2 ^ 14) hb).trans_le (grid_Q_ge p)
  have hb' : (0 : ℝ) < p.b := by exact_mod_cast hb
  have hP := (grid_lastPrime_prime p hb).pos
  have hP' : (0 : ℝ) < p.lastPrime := by exact_mod_cast hP
  have hlogP := grid_log_lastPrime_le p hb hj
  calc
    Real.logb 2 p.Q ≤ Real.logb 2 (2 ^ (14 : ℕ) * (p.b : ℝ) * (p.lastPrime : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) hQ (by exact_mod_cast (grid_Q_lt p hb).le)
    _ = 14 + Real.logb 2 p.b + Real.logb 2 p.lastPrime := by
      rw [Real.logb_mul (by positivity) hP'.ne', Real.logb_mul (by norm_num) hb'.ne',
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    _ ≤ _ := by
      have h₁ : (1 : ℝ) ≤ p.j := by exact_mod_cast (show 1 ≤ p.j by omega)
      linarith only [grid_log_b_le_j p hb, hlogP, logb_nat_le p.j, h₁]

end LevelledHE.Lib.GRead

end
