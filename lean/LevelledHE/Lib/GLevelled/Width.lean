module

public import LevelledHE.Defs.G.LevelledEfficiency
public import LevelledHE.Defs.G.ClosedEfficiency
public import LevelledHE.Lib.GRead.SizeEstimates
public import LevelledHE.Lib.GSetup.ParamScale

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Filter

private theorem pow_clog_two_le_double {n : ℕ} (hn : 1 < n) :
    2 ^ Nat.clog 2 n ≤ 2 * n := by
  have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have hpred := Nat.pow_pred_clog_lt_self 2 hn
  calc
    2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n).pred * 2 := by
      rw [← pow_succ, ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos hpos]
    _ ≤ 2 * n := by omega

private theorem nu_upper (p : Params) : p.nu ≤ 2 ^ 17 * (p.v ^ 2 + 1) := by
  change 2 ^ Nat.clog 2 (2 ^ 16 * (p.v ^ 2 + 1)) ≤ 2 ^ 17 * (p.v ^ 2 + 1)
  have h : 1 < 2 ^ 16 * (p.v ^ 2 + 1) := by
    calc
      1 < 2 ^ 16 := by decide
      _ ≤ 2 ^ 16 * (p.v ^ 2 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  calc
    _ ≤ 2 * (2 ^ 16 * (p.v ^ 2 + 1)) := pow_clog_two_le_double h
    _ = _ := by rw [← Nat.mul_assoc, ← pow_succ' 2 16]

private theorem laneWidth_le (p : Grid) (hb : 1 ≤ p.b) (hj : 2 ≤ p.j) :
    (laneWidth p : ℝ) ≤ (2 : ℝ) ^ 21 * (p.b : ℝ) ^ 4 := by
  have hb' : (1 : ℝ) ≤ p.b := by exact_mod_cast hb
  have hj' : (p.j : ℝ) ≤ p.b := by exact_mod_cast GRead.grid_j_le p
  have hr : (p.r : ℝ) ≤ 15 * p.b := by
    have hr' : (p.r : ℝ) ≤ 14 + p.j := by exact_mod_cast GRead.grid_r_le p
    linarith only [hr', hj', hb']
  have hQ : (Nat.clog 2 p.Q : ℝ) ≤ 31 * p.b := by
    have hlo := Params.clog_le_logb_add_one p.Q_pos
    linarith only [hlo, GRead.grid_log_Q_le p hb hj, hj', hb']
  have hU : (p.uBits : ℝ) ≤ 16 * p.b := by
    have he : Real.logb 2 p.U = p.uBits := by
      rw [Grid.U, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hlog := GRead.grid_log_U_le p hb hj
    rw [he] at hlog
    linarith only [hlog, GRead.logb_nat_le p.j, hj']
  have hsum : (p.primes.sum : ℝ) ≤ 32 * (15 * (p.b : ℝ)) ^ 3 := by
    have h0 : (p.primes.sum : ℝ) ≤ 32 * (p.r : ℝ) ^ 3 := by
      exact_mod_cast GRead.grid_primes_sum_le p hb
    exact h0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 3) (by norm_num))
  have hprod := mul_le_mul hU hsum (Nat.cast_nonneg _) (by positivity : 0 ≤ 16 * (p.b : ℝ))
  have hQ' := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) p.b)
  have hb2 : (p.b : ℝ) ^ 2 ≤ (p.b : ℝ) ^ 4 := pow_le_pow_right₀ hb' (by decide)
  have hb0 : (1 : ℝ) ≤ (p.b : ℝ) ^ 4 := one_le_pow₀ hb'
  unfold laneWidth
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  norm_num only [show (2 : ℝ) ^ 21 = 2097152 by norm_num]
  nlinarith only [hprod, hQ', hb2, hb0]

private theorem closed_width_le_power (lam : ℕ) :
    (closedEvalWidth (G.params lam) : ℝ) ≤ (2 : ℝ) ^ 40 * ((G.params lam).b : ℝ) ^ 6 := by
  let p := G.params lam
  have hbNat : 1 ≤ p.b := (show 1 ≤ p.v ^ 4 + 8 by omega).trans (GSetup.params_b_fourth lam)
  have hj : 2 ≤ p.j := by
    have hlo := GSetup.params_b_fourth lam
    change 1 < Nat.clog 2 (p.b + 1)
    exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by
      have : 8 ≤ p.b := (Nat.le_add_left ..).trans hlo
      omega)
  have hvle : p.v ≤ p.b :=
    (Nat.le_self_pow (by decide) _).trans ((Nat.le_add_right _ _).trans (GSetup.params_b_fourth lam))
  have hb' : (1 : ℝ) ≤ p.b := by exact_mod_cast hbNat
  have hv' : (p.v : ℝ) ≤ p.b := by exact_mod_cast hvle
  have hnu0 : (p.nu : ℝ) ≤ (2 : ℝ) ^ 17 * ((p.v : ℝ) ^ 2 + 1) := by exact_mod_cast nu_upper p
  have hν : (p.nu : ℝ) ≤ (2 : ℝ) ^ 18 * (p.b : ℝ) ^ 2 := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) p.v) hv' 2
    have hb2 : (1 : ℝ) ≤ (p.b : ℝ) ^ 2 := one_le_pow₀ hb'
    rw [show (2 : ℝ) ^ 17 = 131072 by norm_num] at hnu0
    rw [show (2 : ℝ) ^ 18 = 262144 by norm_num]
    linarith only [hnu0, hp, hb2]
  have hm := mul_le_mul hν (laneWidth_le p.grid hbNat hj) (Nat.cast_nonneg _)
    (by positivity : 0 ≤ (2 : ℝ) ^ 18 * (p.b : ℝ) ^ 2)
  have hb6 : (1 : ℝ) ≤ (p.b : ℝ) ^ 6 := one_le_pow₀ hb'
  change ((1 + p.nu * laneWidth p.grid : ℕ) : ℝ) ≤ _
  push_cast
  change (1 : ℝ) + p.nu * (laneWidth p.grid : ℝ) ≤ (2 : ℝ) ^ 40 * (p.b : ℝ) ^ 6
  change (p.nu : ℝ) * (laneWidth p.grid : ℝ) ≤
    ((2 : ℝ) ^ 18 * (p.b : ℝ) ^ 2) * ((2 : ℝ) ^ 21 * (p.b : ℝ) ^ 4) at hm
  have he : ((2 : ℝ) ^ 18 * (p.b : ℝ) ^ 2) * ((2 : ℝ) ^ 21 * (p.b : ℝ) ^ 4) =
      (2 : ℝ) ^ 39 * (p.b : ℝ) ^ 6 := by ring
  rw [he] at hm
  norm_num only [show (2 : ℝ) ^ 39 = 549755813888 by norm_num,
    show (2 : ℝ) ^ 40 = 1099511627776 by norm_num] at hm ⊢
  linarith only [hm, hb6]

private theorem log_v_le_loglog (lam : ℕ) (h : 4 ≤ lam) :
    Real.logb 2 (G.params lam).v ≤ 2 * Real.logb 2 (Real.logb 2 lam) := by
  let p := G.params lam
  let x := Real.logb 2 (lam : ℝ)
  have hLam : (4 : ℝ) ≤ lam := by exact_mod_cast h
  have hx : 2 ≤ x := by
    change 2 ≤ Real.logb 2 (lam : ℝ)
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num
    exact h
  have hL : Real.logb 2 ((lam : ℝ) + 2) ≤ 1 + x := by
    calc
      _ ≤ Real.logb 2 (2 * (lam : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith only [hLam])
      _ = 1 + x := by
        rw [Real.logb_mul (by norm_num) (by positivity : (lam : ℝ) ≠ 0),
          Real.logb_self_eq_one (by norm_num)]
  have hv : (p.v : ℝ) ≤ 2 * x := by
    have hc := Params.clog_le_logb_add_one (show 1 ≤ lam + 2 by omega)
    change (p.v : ℝ) ≤ Real.logb 2 ((lam + 2 : ℕ) : ℝ) + 1 at hc
    push_cast at hc
    linarith only [hc, hL, hx]
  have ht : 1 ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [hx]), Real.rpow_one]
    exact hx
  calc
    Real.logb 2 p.v ≤ Real.logb 2 (2 * x) :=
      Real.logb_le_logb_of_le (by norm_num) (Params.parameterScale_pos lam) hv
    _ = 1 + Real.logb 2 x := by
      rw [Real.logb_mul (by norm_num) (by linarith only [hx]), Real.logb_self_eq_one (by norm_num)]
    _ ≤ _ := by linarith only [ht]

private theorem closed_width_pos (p : Params) : (0 : ℝ) < closedEvalWidth p := by
  have h : 0 < closedEvalWidth p := by
    unfold closedEvalWidth
    omega
  exact_mod_cast h

private theorem closed_width_log_bound (lam : ℕ) (h : 4 ≤ lam) :
    Real.logb 2 (closedEvalWidth (G.params lam)) ≤
      352 * (Real.logb 2 (Real.logb 2 lam)) ^ (3 / 2 : ℝ) := by
  let p := G.params lam
  let t := Real.logb 2 (Real.logb 2 lam)
  have hb : (0 : ℝ) < p.b := by
    exact_mod_cast (lt_of_lt_of_le (show 0 < p.v ^ 4 + 8 by omega) (GSetup.params_b_fourth lam))
  have ht : 1 ≤ t := by
    have hLam : (4 : ℝ) ≤ lam := by exact_mod_cast h
    change 1 ≤ Real.logb 2 (Real.logb 2 (lam : ℝ))
    have h2 : (2 : ℝ) ≤ Real.logb 2 (lam : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      norm_num
      exact h
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [h2]), Real.rpow_one]
    exact h2
  have h1 : 1 ≤ t ^ (3 / 2 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have hlogv : (0 : ℝ) ≤ Real.logb 2 p.v :=
    Real.logb_nonneg (by norm_num) (Params.one_le_parameterScale lam)
  have hCmp : (Real.logb 2 p.v) ^ (3 / 2 : ℝ) ≤ 4 * t ^ (3 / 2 : ℝ) := by
    refine (Real.rpow_le_rpow hlogv (log_v_le_loglog lam h) (by norm_num)).trans ?_
    change (2 * t) ^ (3 / 2 : ℝ) ≤ _
    rw [Real.mul_rpow (by norm_num) (by linarith only [ht])]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (3 / 2 : ℝ) ≤ 2 by norm_num)).trans_eq
      (by rw [Real.rpow_two]; norm_num)
  have hbLog : Real.logb 2 p.b ≤ 52 * t ^ (3 / 2 : ℝ) := by
    have hU := (GSetup.params_log_b_bounds_of_pos lam (by omega)).2
    linarith only [hU, hCmp]
  have hwidth := closed_width_pos p
  calc
    Real.logb 2 (closedEvalWidth p) ≤ Real.logb 2 ((2 : ℝ) ^ (40 : ℕ) * (p.b : ℝ) ^ 6) :=
      Real.logb_le_logb_of_le (by norm_num) hwidth (closed_width_le_power lam)
    _ = 40 + 6 * Real.logb 2 p.b := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    _ ≤ _ := by linarith only [hbLog, h1]

private theorem loglog_sqrt_mul {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt t * t = t ^ (3 / 2 : ℝ) := by
  rw [mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_one_add' ht (by norm_num)]
  congr 1
  norm_num

/-- A uniform compactness bound for the closed ciphertext, including its extra tag bit. -/
theorem closed_width_bound :
    ∀ᶠ lam : ℕ in atTop, (closedEvalWidth (G.params lam) : ℝ) ≤
      (Real.logb 2 lam) ^ (352 * Real.sqrt (Real.logb 2 (Real.logb 2 lam))) := by
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with lam hl
  let x := Real.logb 2 (lam : ℝ)
  let t := Real.logb 2 x
  have hx : 1 ≤ x := by
    change 1 ≤ Real.logb 2 (lam : ℝ)
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact_mod_cast (show 2 ≤ lam by omega)
  have ht : 0 ≤ t := Real.logb_nonneg (by norm_num) hx
  have hx' : 0 < x := by linarith only [hx]
  have hwidth := closed_width_pos (G.params lam)
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hwidth (Real.rpow_pos_of_pos hx' _)).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos hx']
  change Real.logb 2 (closedEvalWidth (G.params lam)) ≤ (352 * Real.sqrt t) * t
  rw [mul_assoc, loglog_sqrt_mul ht]
  exact closed_width_log_bound lam hl

/-- The same compactness estimate also bounds the ciphertext by every positive power of
the security parameter. -/
theorem closed_width_subpolynomial (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ lam : ℕ in atTop, (closedEvalWidth (G.params lam) : ℝ) ≤ (lam : ℝ) ^ ε := by
  have hLog := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
    tendsto_natCast_atTop_atTop
  have ht := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp hLog
  have little := ((Params.isLittleO_logb_pow_rpow (show (0 : ℝ) < 1 by norm_num) 2).const_mul_left
    (352 : ℝ)).comp_tendsto hLog
  filter_upwards [eventually_ge_atTop (4 : ℕ), ht.eventually_ge_atTop (1 : ℝ),
    little.bound hε] with lam hl ht' hLittle
  let p := G.params lam
  let x := Real.logb 2 (lam : ℝ)
  let t := Real.logb 2 x
  have hx : 0 < x := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < lam by omega))
  change 1 ≤ t at ht'
  change ‖352 * t ^ 2‖ ≤ ε * ‖x ^ (1 : ℝ)‖ at hLittle
  rw [Real.rpow_one, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hx.le] at hLittle
  have hCmp : t ^ (3 / 2 : ℝ) ≤ t ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht' (by norm_num)
  have hwidth := closed_width_pos p
  have hlam : (0 : ℝ) < lam := by positivity
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hwidth (Real.rpow_pos_of_pos hlam _)).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos hlam]
  calc
    _ ≤ 352 * t ^ (3 / 2 : ℝ) := closed_width_log_bound lam hl
    _ ≤ 352 * t ^ 2 := mul_le_mul_of_nonneg_left hCmp (by norm_num)
    _ ≤ _ := hLittle

theorem levelled_width_bound :
    LevelledWidthBound 352 (fun lam => levelledOutputWidth (G.params lam)) := by
  have hCmp (lam : ℕ) :
      (levelledOutputWidth (G.params lam) : ℝ) ≤ closedEvalWidth (G.params lam) := by
    exact_mod_cast (show levelledOutputWidth (G.params lam) ≤ closedEvalWidth (G.params lam)
      from Nat.le_add_left _ _)
  exact ⟨closed_width_bound.mono (fun lam h => (hCmp lam).trans h),
    fun ε hε => (closed_width_subpolynomial ε hε).mono (fun lam h => (hCmp lam).trans h)⟩

end LevelledHE.Lib.GLevelled
end
