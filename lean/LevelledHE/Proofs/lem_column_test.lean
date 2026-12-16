module

public import LevelledHE.Statements.lem_column_test
public import LevelledHE.Lib.Tails.ColumnTest
import LevelledHE.Proofs.lem_hoeffding

/-! Proof of `lem_column_test`. -/

@[expose] public section

namespace LevelledHE

theorem lem_column_test : Statements.lem_column_test :=
  Lib.Tails.column_test_of_hoeffding lem_hoeffding

end LevelledHE

end
