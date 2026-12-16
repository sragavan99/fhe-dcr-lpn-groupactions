module

public import LevelledHE.Statements.lem_g_sizes
public import LevelledHE.Lib.GRead.SizeAsymptotics

@[expose] public section

namespace LevelledHE

open G Filter Asymptotics Lib.GRead

theorem lem_g_sizes : Statements.lem_g_sizes := by
  constructor
  · intro p hb
    refine ⟨grid_r_le p, grid_lastPrime_le p hb, grid_primes_sum_le p hb, grid_Q_lt p hb,
      lower_grid_U p, upper_grid_U p hb, ?_, log_dictionary_le p, grid_sampling_error p⟩
    dsimp only
    intro i hi _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact ⟨by simpa only [Nat.succ_sub_one] using kappa_closed_form p n,
      degree_closed_form_sub p (n + 1)⟩
  · refine ⟨params_j_isTheta, params_W_isBigO, params_log_jg_isBigO_sqrt_j,
      params_log_jg_isBigO, params_log_jg_isLittleO_logv, (fun _ => params_jg_isLittleO_rpow), ?_,
      params_log_J_isLittleO_v, params_log_b_isLittleO_v, params_log_Q_isLittleO_v,
      params_log_U_isLittleO_v, params_log_lastPrime_isLittleO_v, params_log_kappa_isLittleO_v,
      params_log_g_isLittleO_v⟩
    exact params_W_isLittleO_v.congr_left fun lam => by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

end LevelledHE

end
