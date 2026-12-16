module

public import LevelledHE.Lib.Params.Scale

/-! The logarithmic scale and the uniform size bounds used by the parameter asymptotics.
The first version's estimates in `LevelledHE.Lib.Params.Scale` transfer to the rounded scale. -/

@[expose] public section

namespace LevelledHE.Lib.Params

open Filter Asymptotics Real

/-- The rounded scale `v` of the parameter construction, regarded as a real. -/
def parameterScale (lam : ℕ) : ℝ := logLam lam

/-- The binary logarithm of the rounded scale. -/
noncomputable def logParameterScale (lam : ℕ) : ℝ := logb 2 (parameterScale lam)

theorem one_le_parameterScale (lam : ℕ) : 1 ≤ parameterScale lam := by
  unfold parameterScale
  exact_mod_cast one_le_logLam lam

theorem parameterScale_pos (lam : ℕ) : 0 < parameterScale lam :=
  zero_lt_one.trans_le (one_le_parameterScale lam)

theorem tendsto_parameterScale : Tendsto parameterScale atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [logLam_bounds, tendsto_logSize.eventually_ge_atTop b] with _ hv hb
  exact hb.trans hv.1

theorem tendsto_logParameterScale : Tendsto logParameterScale atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_parameterScale

theorem eventually_mul_logParameterScale_pow_lt_rpow {s : ℝ} (hs : 0 < s) (C : ℝ) (k : ℕ) :
    ∀ᶠ lam in atTop, C * logParameterScale lam ^ k < parameterScale lam ^ s := by
  have ho := ((isLittleO_logb_pow_rpow hs k).const_mul_left C).comp_tendsto tendsto_parameterScale
  filter_upwards [ho.bound (by norm_num : (0 : ℝ) < 1 / 2)] with lam h
  have hp : 0 < parameterScale lam ^ s := Real.rpow_pos_of_pos (parameterScale_pos lam) s
  change ‖C * logParameterScale lam ^ k‖ ≤ (1 / 2 : ℝ) * ‖parameterScale lam ^ s‖ at h
  rw [Real.norm_of_nonneg hp.le] at h
  exact (le_abs_self _).trans_lt (h.trans_lt (by linarith only [hp]))

theorem eventually_le_mul_rpow_div_parameterScale {s c : ℝ} (hs : 1 < s) (hc : 0 < c) (M : ℝ) :
    ∀ᶠ lam in atTop, M ≤ c * parameterScale lam ^ s / parameterScale lam := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hs)).comp tendsto_parameterScale
  filter_upwards [ht.eventually_ge_atTop (M / c)] with lam h
  change M / c ≤ parameterScale lam ^ (s - 1) at h
  rw [Real.rpow_sub_one (parameterScale_pos lam).ne'] at h
  calc
    M ≤ (parameterScale lam ^ s / parameterScale lam) * c := (div_le_iff₀ hc).mp h
    _ = c * parameterScale lam ^ s / parameterScale lam := by rw [div_mul_eq_mul_div, mul_comm]

theorem t_bounds_parameterScale {θ : ℚ} (hθ : 0 ≤ θ) (α δ' : ℚ) (lam : ℕ) :
    parameterScale lam ^ (θ : ℝ) ≤ ((params α θ δ' lam).t : ℝ) ∧
      ((params α θ δ' lam).t : ℝ) ≤ 2 * parameterScale lam ^ (θ : ℝ) := by
  refine ⟨logLam_rpow_le_t α θ δ' lam, (Sanity.Width.t_lt α θ δ' lam).le.trans ?_⟩
  have h := Real.one_le_rpow (one_le_parameterScale lam) (by exact_mod_cast hθ : (0 : ℝ) ≤ θ)
  change parameterScale lam ^ (θ : ℝ) + 1 ≤ _
  linarith only [h]

theorem t_isTheta_parameterScale {θ : ℚ} (hθ : 0 ≤ θ) (α δ' : ℚ) :
    (fun lam => ((params α θ δ' lam).t : ℝ)) =Θ[atTop] fun lam => parameterScale lam ^ (θ : ℝ) := by
  apply isTheta_of_eventually_bounds (c := 1) (C := 2) one_pos
  exact Eventually.of_forall fun lam =>
    ⟨Real.rpow_nonneg (parameterScale_pos lam).le _,
      by simpa only [one_mul] using (t_bounds_parameterScale hθ α δ' lam).1,
      (t_bounds_parameterScale hθ α δ' lam).2⟩

theorem eventually_parameter_prime_bounds {θ : ℚ} (hpc : Statements.lem_prime_counts) (hθ : 1 ≤ θ) (α δ' : ℚ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ lam in atTop,
      ((params α θ δ' lam).Rlist.length : ℝ) ≤ C * logParameterScale lam ∧
      ∀ r ∈ (params α θ δ' lam).Rlist, (r : ℝ) ≤ C * logParameterScale lam := by
  obtain ⟨C, hC, hR⟩ := eventually_small_prime_bounds hpc hθ α δ'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hR, logLam_bounds, tendsto_logSize.eventually_gt_atTop 0] with lam hR hv hz
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hz hv.1
  have hbound : C * logLogSize lam ≤ C * logParameterScale lam :=
    mul_le_mul_of_nonneg_left h (zero_le_one.trans hC)
  exact ⟨hR.1.trans hbound, fun r hr => (hR.2 r hr).trans hbound⟩

theorem eventually_parameter_dimension_bounds {α θ : ℚ} (hpc : Statements.lem_prime_counts) (hθ : 1 ≤ θ)
    (hα : 0 < α) (δ' : ℚ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ lam in atTop, ∀ r ∈ (params α θ δ' lam).Rlist,
      parameterScale lam ^ (α : ℝ) ≤ ((params α θ δ' lam).n r : ℝ) ∧
      ((params α θ δ' lam).n r : ℝ) ≤ C * parameterScale lam ^ (α : ℝ) := by
  obtain ⟨C, hC, hn⟩ := eventually_dimension_bounds hpc hθ hα δ'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hn, logLam_bounds, tendsto_logSize.eventually_ge_atTop 0] with lam hn hv hz
  intro r hr
  let p := params α θ δ' lam
  have hx : 0 ≤ parameterScale lam ^ (α : ℝ) := Real.rpow_nonneg (parameterScale_pos lam).le _
  have hN : p.nstar ≤ p.n r := Nat.le_add_right _ _
  have hα' : (0 : ℝ) ≤ α := by exact_mod_cast hα.le
  refine ⟨?_, (hn r hr).2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hz hv.1 hα') (zero_le_one.trans hC))⟩
  calc
    parameterScale lam ^ (α : ℝ) ≤ 2 * parameterScale lam ^ (α : ℝ) := by linarith only [hx]
    _ ≤ (p.nstar : ℝ) := two_logLam_rpow_le_nstar α θ δ' lam
    _ ≤ (p.n r : ℝ) := by exact_mod_cast hN

end LevelledHE.Lib.Params

end
