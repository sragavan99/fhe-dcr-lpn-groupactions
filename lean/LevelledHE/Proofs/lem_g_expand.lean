module

public import LevelledHE.Statements.lem_g_expand
public import LevelledHE.Lib.GInfraAlt.GateExpansion
public import LevelledHE.Lib.GRead.ExpansionMachine

@[expose] public section

namespace LevelledHE

theorem lem_g_expand : Statements.lem_g_expand :=
  ⟨Lib.GInfraAlt.gateExpansion_algebraic, Lib.GRead.gateExpansion_wordRAM⟩

end LevelledHE

end
