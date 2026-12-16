module

public import LevelledHE.Lib.Params.Noise
public import LevelledHE.Defs.Assumptions

/-! The four divergent parameter ratios and the LPN prime range. Adapted from the first version's
`LevelledHE.Lib.Params.Ratios` at the rounded scale. -/

@[expose] public section

namespace LevelledHE.Lib.Params

open Real Filter Sanity.Params

variable {εD δ εL : ℝ} {α θ δ' : ℚ}

theorem tendsto_dcrExponent_div_parameterScale (h : IsTemplate εD δ εL α θ δ') :
    Tendsto (fun lam => dcrExponent εD (params α θ δ' lam).t / parameterScale lam) atTop atTop := by
  have hD := (IsTemplate.standing h).2.2.1
  have hθ : (1 : ℝ) ≤ θ := by exact_mod_cast h.one_le_theta
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [eventually_le_mul_rpow_div_parameterScale h.one_lt_theta_mul_eps one_pos M,
     tendsto_parameterScale.eventually_ge_atTop 2] with lam hM hx
  have ht := t_bounds_parameterScale (zero_le_one.trans h.one_le_theta) α δ' lam
  have hx₀ : 0 < parameterScale lam := zero_lt_two.trans_le hx
  have hxθ : 2 ≤ parameterScale lam ^ (θ : ℝ) := by
    calc
      2 ≤ parameterScale lam := hx
      _ = parameterScale lam ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ parameterScale lam ^ (θ : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_trans one_le_two hx) hθ
  change M ≤ (2 * ((params α θ δ' lam).t : ℝ) - 2) ^ εD / parameterScale lam
  refine hM.trans ((div_le_div_iff_of_pos_right hx₀).2 ?_)
  rw [one_mul, Real.rpow_mul hx₀.le]
  exact Real.rpow_le_rpow (zero_le_two.trans hxθ) (by linarith only [ht.1, hxθ]) hD.le

theorem eventually_le_n_div_parameterScale (hpc : Statements.lem_prime_counts)
    (h : IsTemplate εD δ εL α θ δ') (M : ℝ) :
    ∀ᶠ lam in atTop, ∀ r ∈ (params α θ δ' lam).Rlist,
      M ≤ ((params α θ δ' lam).n r : ℝ) / parameterScale lam := by
  have hα := template_one_lt_alpha h
  have hα' : (1 : ℝ) < α := by exact_mod_cast hα
  obtain ⟨_, _, hn⟩ := eventually_parameter_dimension_bounds hpc h.one_le_theta (zero_lt_one.trans hα) δ'
  filter_upwards [eventually_le_mul_rpow_div_parameterScale hα' one_pos M, hn,
    tendsto_parameterScale.eventually_gt_atTop 0] with lam hM hn hx
  intro r hr
  rw [one_mul] at hM
  exact hM.trans (div_le_div_of_nonneg_right (hn r hr).1 hx.le)

theorem eventually_le_n_rpow_div_parameterScale (hpc : Statements.lem_prime_counts)
    (h : IsTemplate εD δ εL α θ δ') (M : ℝ) :
    ∀ᶠ lam in atTop, ∀ r ∈ (params α θ δ' lam).Rlist,
      M ≤ ((params α θ δ' lam).n r : ℝ) ^ εL / parameterScale lam := by
  have hL := (IsTemplate.standing h).2.2.2
  obtain ⟨_, _, hn⟩ := eventually_parameter_dimension_bounds hpc h.one_le_theta
    (zero_lt_one.trans_le (template_one_le_alpha h)) δ'
  filter_upwards [eventually_le_mul_rpow_div_parameterScale h.one_lt_alpha_mul_c one_pos M, hn,
    tendsto_parameterScale.eventually_gt_atTop 0] with lam hM hn hx
  intro r hr
  rw [one_mul, Real.rpow_mul hx.le] at hM
  exact hM.trans (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) (hn r hr).1 hL.le) hx.le)

theorem eventually_le_d_tau_div_parameterScale (hpc : Statements.lem_prime_counts)
    (h : IsTemplate εD δ εL α θ δ') (M : ℝ) :
    ∀ᶠ lam in atTop, ∀ r ∈ (params α θ δ' lam).Rlist,
      M ≤ ((params α θ δ' lam).d r : ℝ) * (params α θ δ' lam).tau r / parameterScale lam := by
  obtain ⟨c, _, hc, hd⟩ := eventually_d_tau_bounds hpc h
  filter_upwards [eventually_le_mul_rpow_div_parameterScale (weightExponent_bounds h).1 hc M, hd] with lam hM hd
  intro r hr
  exact hM.trans (div_le_div_of_nonneg_right (hd r hr).1 (parameterScale_pos lam).le)

theorem eventually_small_prime_le_log_dimension_sq (hpc : Statements.lem_prime_counts)
    (h : IsTemplate εD δ εL α θ δ') :
    ∀ᶠ lam in atTop, ∀ r ∈ (params α θ δ' lam).Rlist,
      (r : ℝ) ≤ Real.logb 2 ((params α θ δ' lam).n r) ^ 2 := by
  have hα : (1 : ℝ) ≤ α := by exact_mod_cast template_one_le_alpha h
  obtain ⟨C, hC, hR⟩ := eventually_parameter_prime_bounds hpc h.one_le_theta α δ'
  obtain ⟨_, _, hn⟩ := eventually_parameter_dimension_bounds hpc h.one_le_theta
    (zero_lt_one.trans_le (template_one_le_alpha h)) δ'
  filter_upwards [hR, hn, tendsto_parameterScale.eventually_gt_atTop 0,
    tendsto_logParameterScale.eventually_ge_atTop C] with lam hR hn hx hy
  intro r hr
  have hy₀ : 0 ≤ logParameterScale lam := zero_le_one.trans (hC.trans hy)
  have hlog := log_dimension_ge hx (hn r hr).1
  calc
    (r : ℝ) ≤ C * logParameterScale lam := hR.2 r hr
    _ ≤ logParameterScale lam ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hy hy₀
    _ ≤ Real.logb 2 ((params α θ δ' lam).n r) ^ 2 := by
      exact pow_le_pow_left₀ hy₀ ((le_mul_of_one_le_left hy₀ hα).trans hlog) 2

end LevelledHE.Lib.Params

end
