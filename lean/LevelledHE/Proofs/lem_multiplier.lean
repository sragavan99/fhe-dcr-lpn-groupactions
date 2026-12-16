module

public import LevelledHE.Statements.lem_multiplier
public import LevelledHE.Lib.Arith.MultiplierTime
public import LevelledHE.Proofs.lem_adder

/-! Proof of the uniform schoolbook multiplier. -/

@[expose] public section

namespace LevelledHE

theorem lem_multiplier : Statements.lem_multiplier := Lib.Arith.multiplier_of_adder lem_adder

end LevelledHE

end
