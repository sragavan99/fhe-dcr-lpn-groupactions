module

public import LevelledHE.Statements.lem_recurrence
public import LevelledHE.Lib.Slots.Recurrence
public import LevelledHE.Proofs.lem_one_slot
public import LevelledHE.Proofs.lem_paillier

/-! Proof of `lem:recurrence` by induction on the circuit level. -/

@[expose] public section

namespace LevelledHE

theorem lem_recurrence : Statements.lem_recurrence :=
  Lib.Slots.recurrence_of_one_slot lem_one_slot lem_paillier

end LevelledHE

end
