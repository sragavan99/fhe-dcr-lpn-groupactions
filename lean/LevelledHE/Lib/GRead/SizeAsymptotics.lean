module

public import LevelledHE.Lib.GRead.SizeEstimates
public import LevelledHE.Lib.GSetup.ParamScale

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Filter Asymptotics

abbrev paramBitLengthCeilingLog (lam : ℕ) : ℝ := (G.params lam).j
abbrev paramDegreeProduct (lam : ℕ) : ℝ := ((G.params lam).j * (G.params lam).g : ℕ)
noncomputable abbrev logParamDegreeProduct (lam : ℕ) : ℝ := Real.logb 2 (paramDegreeProduct lam)

private theorem params_b_pos (lam : ℕ) : 1 ≤ (G.params lam).b := by
  have := GSetup.params_b_fourth lam
  omega

private theorem params_j_ge_two (lam : ℕ) : 2 ≤ (G.params lam).j := by
  have h' := GSetup.params_b_fourth lam
  change 1 < Nat.clog 2 ((G.params lam).b + 1)
  exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)

private theorem eventually_params_j_bounds :
    ∀ᶠ lam : ℕ in atTop, Params.logParameterScale lam ^ (3 / 2 : ℝ) ≤ paramBitLengthCeilingLog lam ∧
      paramBitLengthCeilingLog lam ≤ 16 * Params.logParameterScale lam ^ (3 / 2 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with lam h
  obtain ⟨hL, hU⟩ := GSetup.params_log_b_bounds_of_pos lam h
  let p := G.params lam
  have ht := one_le_logb_nat (GSetup.params_v_ge_two lam h)
  have hp : (0 : ℝ) < p.b := by exact_mod_cast params_b_pos lam
  have hp' : (1 : ℝ) ≤ p.b := by exact_mod_cast params_b_pos lam
  have hlog : Real.logb 2 ((p.b + 1 : ℕ) : ℝ) ≤ 1 + Real.logb 2 p.b := by
    calc
      Real.logb 2 ((p.b + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * (p.b : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by push_cast; linarith)
      _ = _ := by rw [Real.logb_mul (by norm_num) hp.ne', Real.logb_self_eq_one (by norm_num)]
  have hj : paramBitLengthCeilingLog lam ≤ Real.logb 2 ((p.b + 1 : ℕ) : ℝ) + 1 :=
    Params.clog_le_logb_add_one (Nat.succ_pos p.b)
  refine ⟨hL.trans (grid_log_b_le_j p.grid (params_b_pos lam)), ?_⟩
  have h₁ : 1 ≤ Params.logParameterScale lam ^ (3 / 2 : ℝ) := Real.one_le_rpow ht (by norm_num)
  change Real.logb 2 p.b ≤ 13 * Params.logParameterScale lam ^ (3 / 2 : ℝ) at hU
  linarith only [hU, hlog, hj, h₁]

theorem params_j_isTheta :
    paramBitLengthCeilingLog =Θ[atTop] fun lam => Params.logParameterScale lam ^ (3 / 2 : ℝ) := by
  apply Params.isTheta_of_eventually_bounds (c := 1) (C := 16) one_pos
  filter_upwards [eventually_params_j_bounds] with lam hm
  exact ⟨Real.rpow_nonneg (logb_nat_nonneg (Params.one_le_logLam lam)) _,
    by simpa only [one_mul] using hm.1, hm.2⟩

theorem params_W_isBigO :
    (fun lam => ((G.params lam).W : ℝ)) =O[atTop] fun lam => paramBitLengthCeilingLog lam * Real.logb 2 (paramBitLengthCeilingLog lam) := by
  apply Params.isBigO_of_eventually_le_mul (C := 96480) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with lam h
  exact ⟨by positivity, by
    simpa only [mul_assoc] using grid_W_le (G.params lam).grid (params_b_pos lam) (params_j_ge_two lam)⟩

theorem params_log_jg_isBigO_sqrt_j :
    logParamDegreeProduct =O[atTop] fun lam => Real.sqrt (paramBitLengthCeilingLog lam) * Real.logb 2 (paramBitLengthCeilingLog lam) := by
  apply Params.isBigO_of_eventually_le_mul (C := 120000000) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with lam h
  exact ⟨logb_nat_nonneg (grid_jg_pos (G.params lam).grid (params_b_pos lam)), by
    simpa only [mul_assoc] using grid_log_jg_le (G.params lam).grid (params_b_pos lam) (params_j_ge_two lam)⟩

private theorem params_log_j_isBigO :
    (fun lam => Real.logb 2 (paramBitLengthCeilingLog lam)) =O[atTop] fun lam => Real.logb 2 (Params.logParameterScale lam) := by
  apply Params.isBigO_of_eventually_le_mul (C := 6) (by norm_num)
  filter_upwards [Params.tendsto_logParameterScale.eventually_ge_atTop 2, eventually_params_j_bounds,
    eventually_ge_atTop (1 : ℕ)] with lam ht hbounds hlam
  have hj := params_j_ge_two lam
  refine ⟨logb_nat_nonneg (by omega), ?_⟩
  have h₁ : (1 : ℝ) ≤ Real.logb 2 (Params.logParameterScale lam) := by
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) ht)
  have h₂ := Params.logb_le_mul_logb_of_le_mul_rpow h₁ (show 0 < Params.logParameterScale lam by linarith only [ht])
    (show (1 : ℝ) ≤ 16 by norm_num) (show 0 < paramBitLengthCeilingLog lam by exact_mod_cast (show 0 < (G.params lam).j by omega))
    hbounds.2
  rw [show Real.logb 2 16 = 4 by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]; norm_num] at h₂
  linarith only [h₁, h₂]

private theorem params_sqrt_j_isBigO :
    (fun lam => Real.sqrt (paramBitLengthCeilingLog lam)) =O[atTop] fun lam => Params.logParameterScale lam ^ (3 / 4 : ℝ) := by
  have h := params_j_isTheta.1.rpow (r := 1 / 2) (by norm_num)
    (Eventually.of_forall (fun lam => Real.rpow_nonneg (logb_nat_nonneg (Params.one_le_logLam lam)) _))
  apply h.congr (fun _ => (Real.sqrt_eq_rpow _).symm)
  intro lam
  rw [← Real.rpow_mul (logb_nat_nonneg (Params.one_le_logLam lam))]
  congr 1
  norm_num

theorem params_log_jg_isBigO :
    logParamDegreeProduct =O[atTop] fun lam => Params.logParameterScale lam ^ (3 / 4 : ℝ) * Real.logb 2 (Params.logParameterScale lam) :=
  params_log_jg_isBigO_sqrt_j.trans (params_sqrt_j_isBigO.mul params_log_j_isBigO)

theorem params_log_jg_isLittleO_logv :
    logParamDegreeProduct =o[atTop] Params.logParameterScale := by
  apply params_log_jg_isBigO.trans_isLittleO
  have h := (Params.isLittleO_logb_pow_rpow (show (0 : ℝ) < 1 / 4 by norm_num) 1).comp_tendsto
    Params.tendsto_logParameterScale
  have hh := (isBigO_refl (fun lam => Params.logParameterScale lam ^ (3 / 4 : ℝ)) atTop).mul_isLittleO h
  apply hh.congr (fun _ => by simp only [Function.comp_apply, pow_one])
  intro lam
  change Params.logParameterScale lam ^ (3 / 4 : ℝ) * Params.logParameterScale lam ^ (1 / 4 : ℝ) = Params.logParameterScale lam
  have hz : 0 ≤ Params.logParameterScale lam := logb_nat_nonneg (Params.one_le_logLam lam)
  rw [← Real.rpow_add' hz (by norm_num),
    show (3 / 4 + 1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]

theorem params_jg_isLittleO_rpow {ε : ℝ} (hε : 0 < ε) :
    paramDegreeProduct =o[atTop] fun lam => Params.parameterScale lam ^ ε := by
  have hlog := params_log_jg_isLittleO_logv.bound (half_pos hε)
  have hdom : paramDegreeProduct =O[atTop] fun lam => Params.parameterScale lam ^ (ε / 2) := by
    apply Params.isBigO_of_eventually_le_mul (C := 1) (by norm_num)
    filter_upwards [hlog] with lam h
    have hjg : 0 < paramDegreeProduct lam := by
      exact_mod_cast grid_jg_pos (G.params lam).grid (params_b_pos lam)
    have hv : 0 < Params.parameterScale lam := Params.parameterScale_pos lam
    have hl : 0 ≤ Params.logParameterScale lam := logb_nat_nonneg (Params.one_le_logLam lam)
    have hs : 0 ≤ logParamDegreeProduct lam :=
      logb_nat_nonneg (grid_jg_pos (G.params lam).grid (params_b_pos lam))
    rw [Real.norm_of_nonneg hs, Real.norm_of_nonneg hl] at h
    refine ⟨hjg.le, ?_⟩
    rw [one_mul, ← Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hjg (Real.rpow_pos_of_pos hv _),
      Real.logb_rpow_eq_mul_logb_of_pos hv]
    exact h
  apply hdom.trans_isLittleO
  have hLT : ε / 2 < ε := by linarith
  have h := (isLittleO_exp_mul_rpow_of_lt 0 hLT).comp_tendsto
    (Real.tendsto_log_atTop.comp Params.tendsto_parameterScale)
  exact h.congr (fun lam => by simp [Real.rpow_def_of_pos (Params.parameterScale_pos lam), mul_comm])
    (fun lam => by simp [Real.rpow_def_of_pos (Params.parameterScale_pos lam), mul_comm])

private theorem params_j_isBigO_logv_sq :
    paramBitLengthCeilingLog =O[atTop] fun lam => Params.logParameterScale lam ^ (2 : ℕ) := by
  apply Params.isBigO_of_eventually_le_mul (C := 16) (by norm_num)
  filter_upwards [eventually_params_j_bounds, Params.tendsto_logParameterScale.eventually_ge_atTop 1]
    with lam hj ht
  refine ⟨by positivity, hj.2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

private theorem params_logv_pow_isLittleO_v (n : ℕ) :
    (fun lam => Params.logParameterScale lam ^ n) =o[atTop] Params.parameterScale := by
  have h := (Params.isLittleO_logb_pow_rpow (s := 1) (by norm_num) n).comp_tendsto
    Params.tendsto_parameterScale
  exact h.congr (fun _ => rfl) (fun lam => Real.rpow_one (Params.parameterScale lam))

theorem params_j_isLittleO_v : paramBitLengthCeilingLog =o[atTop] Params.parameterScale :=
  params_j_isBigO_logv_sq.trans_isLittleO (params_logv_pow_isLittleO_v 2)

theorem params_W_isLittleO_v : (fun lam => ((G.params lam).W : ℝ)) =o[atTop] Params.parameterScale := by
  have hlog : (fun lam => Real.logb 2 (paramBitLengthCeilingLog lam)) =O[atTop] paramBitLengthCeilingLog := by
    apply Params.isBigO_of_eventually_le_mul (C := 1) (by norm_num)
    exact Eventually.of_forall (fun lam => ⟨logb_nat_nonneg (grid_j_pos (G.params lam).grid (params_b_pos lam)),
      by simpa only [one_mul] using logb_nat_le (G.params lam).j⟩)
  apply (params_W_isBigO.trans ((isBigO_refl paramBitLengthCeilingLog atTop).mul hlog)).trans_isLittleO
  refine ((params_j_isBigO_logv_sq.mul params_j_isBigO_logv_sq).congr_right ?_).trans_isLittleO
    (params_logv_pow_isLittleO_v 4)
  intro lam
  change Params.logParameterScale lam ^ (2 : ℕ) * Params.logParameterScale lam ^ (2 : ℕ) = Params.logParameterScale lam ^ (4 : ℕ)
  ring

theorem params_log_J_isLittleO_v : (fun lam => Real.logb 2 (G.params lam).J) =o[atTop] Params.parameterScale := by
  have h := params_jg_isLittleO_rpow (ε := 1) (by norm_num)
  simp only [Real.rpow_one] at h
  apply IsBigO.trans_isLittleO _ h
  apply Params.isBigO_of_eventually_le_mul (C := 1) (by norm_num)
  apply Eventually.of_forall
  intro lam
  let p := (G.params lam).grid
  exact ⟨logb_nat_nonneg (dictionaryCard_pos p), by simpa only [one_mul] using log_dictionary_le p⟩

theorem params_log_b_isLittleO_v : (fun lam => Real.logb 2 (G.params lam).b) =o[atTop] Params.parameterScale := by
  apply IsBigO.trans_isLittleO _ params_j_isLittleO_v
  apply Params.isBigO_of_eventually_le_mul (C := 1) (by norm_num)
  exact Eventually.of_forall (fun lam => ⟨logb_nat_nonneg (params_b_pos lam), by
    rw [one_mul]
    exact grid_log_b_le_j (G.params lam).grid (params_b_pos lam)⟩)

theorem params_log_Q_isLittleO_v : (fun lam => Real.logb 2 (G.params lam).Q) =o[atTop] Params.parameterScale := by
  apply IsBigO.trans_isLittleO _ params_j_isLittleO_v
  apply Params.isBigO_of_eventually_le_mul (C := 30) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with lam hlam
  let p := (G.params lam).grid
  have hb := params_b_pos lam
  refine ⟨logb_nat_nonneg (Nat.le_trans ?_ (grid_Q_ge p)), grid_log_Q_le p hb (params_j_ge_two lam)⟩
  exact Nat.mul_pos (by decide) hb

theorem params_log_U_isLittleO_v : (fun lam => Real.logb 2 (G.params lam).U) =o[atTop] Params.parameterScale := by
  apply IsBigO.trans_isLittleO _ params_j_isLittleO_v
  apply Params.isBigO_of_eventually_le_mul (C := 16) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with lam hlam
  let p := (G.params lam).grid
  exact ⟨logb_nat_nonneg (Nat.two_pow_pos p.uBits), (grid_log_U_le p (params_b_pos lam)
    (params_j_ge_two lam)).trans (mul_le_mul_of_nonneg_left (logb_nat_le p.j) (by norm_num))⟩

theorem params_log_lastPrime_isLittleO_v :
    (fun lam => Real.logb 2 (G.params lam).lastPrime) =o[atTop] Params.parameterScale := by
  apply IsBigO.trans_isLittleO _ params_j_isLittleO_v
  apply Params.isBigO_of_eventually_le_mul (C := 15) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with lam hlam
  let p := (G.params lam).grid
  exact ⟨logb_nat_nonneg (grid_lastPrime_prime p (params_b_pos lam)).pos,
    (grid_log_lastPrime_le p (params_b_pos lam) (params_j_ge_two lam)).trans
    (mul_le_mul_of_nonneg_left (logb_nat_le p.j) (by norm_num))⟩

private theorem params_jg_isLittleO_v : paramDegreeProduct =o[atTop] Params.parameterScale := by
  simpa only [Real.rpow_one] using params_jg_isLittleO_rpow (ε := 1) (by norm_num)

theorem params_log_kappa_isLittleO_v :
    (fun lam => let p := G.params lam; Real.logb 2 (p.kappa (p.c * p.U))) =o[atTop] Params.parameterScale := by
  apply IsBigO.trans_isLittleO _ params_jg_isLittleO_v
  apply Params.isBigO_of_eventually_le_mul (C := 1) (by norm_num)
  apply Eventually.of_forall
  intro lam
  let p := (G.params lam).grid
  let k := p.kappa (p.c * p.U)
  have hk : 1 ≤ k := by simp only [k, Grid.kappa]; omega
  have h := (grid_kappa_le_g p (params_b_pos lam)).trans
    (Nat.le_mul_of_pos_left p.g (grid_j_pos p (params_b_pos lam)))
  exact ⟨logb_nat_nonneg hk, by
    rw [one_mul]
    exact (logb_nat_le k).trans (by exact_mod_cast h)⟩

theorem params_log_g_isLittleO_v : (fun lam => Real.logb 2 (G.params lam).g) =o[atTop] Params.parameterScale := by
  apply IsBigO.trans_isLittleO _ params_jg_isLittleO_v
  apply Params.isBigO_of_eventually_le_mul (C := 1) (by norm_num)
  apply Eventually.of_forall
  intro lam
  let p := (G.params lam).grid
  have h := Nat.le_mul_of_pos_left p.g (grid_j_pos p (params_b_pos lam))
  exact ⟨logb_nat_nonneg (grid_g_pos p (params_b_pos lam)), by
    rw [one_mul]
    exact (logb_nat_le p.g).trans (by exact_mod_cast h)⟩

end LevelledHE.Lib.GRead

end
