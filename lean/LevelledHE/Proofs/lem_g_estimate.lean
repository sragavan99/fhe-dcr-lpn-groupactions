module

public import LevelledHE.Statements.lem_g_estimate
public import LevelledHE.Lib.GTransition.Estimate

@[expose] public section

namespace LevelledHE

theorem lem_g_estimate : Statements.lem_g_estimate := Lib.GTransition.estimateLabel_of_score_bounds

end LevelledHE

end
