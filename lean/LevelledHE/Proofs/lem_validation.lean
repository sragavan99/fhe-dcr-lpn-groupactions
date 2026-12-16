module

public import LevelledHE.Statements.lem_validation
public import LevelledHE.Lib.Tails.Validation
import LevelledHE.Proofs.lem_hoeffding

/-! Proof of `lem_validation`. -/

@[expose] public section

namespace LevelledHE

theorem lem_validation : Statements.lem_validation :=
  Lib.Tails.validation_of_hoeffding lem_hoeffding

end LevelledHE

end
