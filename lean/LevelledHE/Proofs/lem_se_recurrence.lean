module

public import LevelledHE.Statements.lem_se_recurrence
public import LevelledHE.Lib.SEPairs.Recurrence

@[expose] public section

namespace LevelledHE

theorem lem_se_recurrence : Statements.lem_se_recurrence :=
  Lib.SEPairs.se_recurrence_of_one_slot

end LevelledHE

end
