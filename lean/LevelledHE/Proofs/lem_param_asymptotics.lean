module

public import LevelledHE.Statements.lem_param_asymptotics
public import LevelledHE.Proofs.lem_admissible
public import LevelledHE.Proofs.lem_prime_counts
public import LevelledHE.Lib.Params.Ratios
public import LevelledHE.Lib.Params.Tests

/-! The parameter estimates and eventual setup tests in paper-v2 app_params.tex. -/

@[expose] public section

namespace LevelledHE

open Filter Asymptotics Lib.Params

theorem lem_param_asymptotics : Statements.lem_param_asymptotics := by
  intro εD δ εL α θ δ' h
  have hα := zero_lt_one.trans_le (template_one_le_alpha h)
  obtain ⟨C, hC, hR⟩ := eventually_parameter_prime_bounds lem_prime_counts h.one_le_theta α δ'
  obtain ⟨A, _, hn⟩ := eventually_parameter_dimension_bounds lem_prime_counts h.one_le_theta hα δ'
  have ht₅ (lam r : ℕ) : 4 * (params α θ δ' lam).t ≤ 2 * (params α θ δ' lam).n r + 1 :=
    four_t_le_two_n_add_one h.theta_le_alpha δ' lam r
  have ht₃ (lam : ℕ) (ht : 64 ≤ (params α θ δ' lam).t) :
      TransitionParams.crtProductBound (params α θ δ' lam).t (params α θ δ' lam).Kstar <
        (params α θ δ' lam).Plist.prod ∧
        (params α θ δ' lam).T < (params α θ δ' lam).Rlist.prod :=
    (lem_prime_counts.2 α θ δ' lam ht).2.2
  have hsetup : ∀ᶠ lam in atTop, SetupTests α θ δ' lam := by
    filter_upwards [eventually_t_ge h.one_le_theta α δ' 64, eventually_modulus_tests h.one_le_theta α δ',
      eventually_Rlist_length_lt_nstar lem_prime_counts h.one_le_theta hα δ',
      eventually_tau_lt_eighth lem_prime_counts h, eventually_dictionary_budget lem_prime_counts h,
      eventually_precision_test lem_admissible lem_prime_counts h,
      eventually_sampler_caps_test lem_prime_counts h] with lam ht hm hcard hτ hg hprec hcaps
    exact ⟨ht, hm.1, (ht₃ lam ht).1, (ht₃ lam ht).2, hcard, fun r _ => ht₅ lam r,
      hτ, hg, hm.2.1, hm.2.2, hprec, hcaps⟩
  obtain ⟨D, _, hdeg⟩ := eventually_field_degree_bounds lem_prime_counts h
  dsimp only
  exact ⟨t_isTheta_parameterScale (zero_le_one.trans h.one_le_theta) α δ',
    ⟨C, hR.mono fun _ hr => hr.2⟩,
    isBigO_of_eventually_le_mul (zero_le_one.trans hC) (hR.mono fun _ hr => ⟨Nat.cast_nonneg _, hr.1⟩),
    ⟨1, A, one_pos, hn.mono fun _ hn r hr => ⟨by simpa only [one_mul, parameterScale] using (hn r hr).1, (hn r hr).2⟩⟩,
    eventually_d_tau_bounds lem_prime_counts h, eventually_weight_cap_bounds lem_prime_counts h,
    numVars_isBigO lem_prime_counts h, ⟨D, hdeg⟩, recurrence_isBigO h.one_le_theta α δ',
    fun lam r _ => ht₅ lam r, fun lam ht => (ht₃ lam ht).1, fun lam ht => (ht₃ lam ht).2, hsetup,
    tendsto_dcrExponent_div_parameterScale h, eventually_le_n_rpow_div_parameterScale lem_prime_counts h,
    eventually_le_n_div_parameterScale lem_prime_counts h,
    eventually_le_d_tau_div_parameterScale lem_prime_counts h,
    eventually_small_prime_le_log_dimension_sq lem_prime_counts h⟩

end LevelledHE

end
