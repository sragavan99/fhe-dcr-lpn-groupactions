module

public import LevelledHE.Statements.lem_weight_cap
public import LevelledHE.Proofs.lem_chernoff
public import LevelledHE.Proofs.lem_param_asymptotics
public import LevelledHE.Lib.Reductions.MaskTail

@[expose] public section

namespace LevelledHE

open Lib.Reductions

theorem lem_weight_cap : Statements.lem_weight_cap := by
  intro εD δ εL α θ δ' hT r inst hr
  exact ⟨fun lam hsetup => params_mask_weight_tail lem_chernoff hsetup (hr lam hsetup),
    negligible_params_mask_weight_bound lem_param_asymptotics hT r hr⟩

end LevelledHE

end
