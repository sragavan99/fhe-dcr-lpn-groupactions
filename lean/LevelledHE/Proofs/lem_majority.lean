module

public import LevelledHE.Statements.lem_majority
public import LevelledHE.Lib.Arith.Majority
public import LevelledHE.Proofs.lem_adder

/-! Proof of the majority circuit's bounds and evaluation. -/

@[expose] public section

namespace LevelledHE

theorem lem_majority : Statements.lem_majority := Lib.Arith.majority_of_adder lem_adder

end LevelledHE

end
