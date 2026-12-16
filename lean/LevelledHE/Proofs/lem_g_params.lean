module

public import LevelledHE.Statements.lem_g_params
public import LevelledHE.Proofs.lem_g_sizes
public import LevelledHE.Lib.GSetup.ParamGrid

@[expose] public section

namespace LevelledHE

open G Lib.GSetup Filter
open scoped Asymptotics

theorem lem_g_params : Statements.lem_g_params := by
  have hsmall : (fun lam : ℕ => (((G.params lam).j * (G.params lam).g : ℕ) : ℝ))
      =o[atTop] (fun lam => ((G.params lam).v : ℝ)) := by
    simpa only [Real.rpow_one] using lem_g_sizes.2.2.2.2.2.2.1 1 (by norm_num)
  exact ⟨params_finite, params_log_b_isBigO, params_b_rpow_div_v_tendsto, params_b_tendsto,
    params_positive_polynomial, params_grid_bounds hsmall, params_family_bounds⟩

end LevelledHE

end
