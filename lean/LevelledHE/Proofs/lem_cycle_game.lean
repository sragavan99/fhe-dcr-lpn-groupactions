module

public import LevelledHE.Statements.lem_cycle_game
public import LevelledHE.Proofs.lem_samplers
public import LevelledHE.Proofs.lem_admissible
public import LevelledHE.Proofs.lem_param_asymptotics
public import LevelledHE.Lib.FHE.CycleSecurity

@[expose] public section

namespace LevelledHE

open Filter Lib.FHE

theorem lem_cycle_game : Statements.lem_cycle_game := by
  intro S εD δ εL _ _ _ _ htemplate
  have hdecay := cycle_samplingError_eventually_le lem_admissible lem_param_asymptotics S htemplate
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, htests, _⟩ :=
    lem_param_asymptotics εD δ εL S.alpha S.theta S.delta' htemplate
  refine ⟨cycleAdvantage_sub_le lem_samplers S, eventually_atTop.mp hdecay, ?_,
    cycleReformat_polyTime, cycleUnformat_polyTime,
    closedGameLaw_secure_iff lem_samplers S htemplate.one_le_theta htests hdecay⟩
  intro lam ht b w hw
  have hlen := cycle_game_word_length ht hw
  exact ⟨cycleUnformat_reformat hlen, cycleReformat_word_length hlen⟩

end LevelledHE

end
