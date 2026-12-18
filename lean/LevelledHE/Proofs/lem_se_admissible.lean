module

public import LevelledHE.Statements.lem_se_admissible
public import LevelledHE.Lib.SEPairsAlt.Admissibility

@[expose] public section

namespace LevelledHE

theorem lem_se_admissible : Statements.lem_se_admissible :=
  Lib.SEPairsAlt.admissible_canonical

end LevelledHE

end
