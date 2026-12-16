module

public import LevelledHE.Statements.lem_g_implement
public import LevelledHE.Lib.GSetup.Adaptive

@[expose] public section

namespace LevelledHE

theorem lem_g_implement : Statements.lem_g_implement := by
  intro F b D valid hCoh
  refine ⟨Lib.GSetup.goodTape_basis F b D valid, ?_⟩
  intro α proc M honly hM hsupport
  exact Lib.GSetup.controller_coin_of_coh F D valid hCoh proc.program proc.initialState
    M honly hM hsupport

end LevelledHE
end
