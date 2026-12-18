module

public import LevelledHE.Statements.lem_se_lane_cost
public import LevelledHE.Lib.SELevelledAlt.LaneTiming

@[expose] public section

namespace LevelledHE

theorem lem_se_lane_cost : Statements.lem_se_lane_cost := by
  obtain ⟨p, hp⟩ := Lib.SELevelledAlt.laneComputation_timed
  exact ⟨p, hp, fun _ _ _ _ _ => rfl⟩

end LevelledHE

end
