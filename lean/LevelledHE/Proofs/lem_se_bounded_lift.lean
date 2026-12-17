module

public import LevelledHE.Statements.lem_se_bounded_lift
public import LevelledHE.Lib.SEPairs.BoundedLift

@[expose] public section

namespace LevelledHE

open Lib.SEPairs

theorem lem_se_bounded_lift : Statements.lem_se_bounded_lift := by
  intro lam tests π pub hN c hc coins
  exact ⟨eval_se_decPoly pub c coins, totalDegree_decPoly_le pub c coins, se_degree_half lam,
    decPoly_bounded_lift lam tests pub hN c hc coins⟩

end LevelledHE

end
