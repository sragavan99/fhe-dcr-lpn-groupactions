module

public import LevelledHE.Statements.lem_g_gate
public import LevelledHE.Lib.GInfraAlt.GatePolynomial
public import LevelledHE.Lib.GInfraAlt.GateExpansionMachine

@[expose] public section

namespace LevelledHE

theorem lem_g_gate : Statements.lem_g_gate :=
  ⟨Lib.GInfraAlt.gatePolynomial_algebraic,
    Lib.GInfraAlt.gatePolynomial_machine_of_expansion
      Lib.GInfraAlt.polyTime_gateMachineMasks Lib.GInfraAlt.gateMachineMasks_eq⟩

end LevelledHE

end
