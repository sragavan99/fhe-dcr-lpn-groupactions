module

public import LevelledHE.Defs.AppCircuit

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Circuits LevelledHE

/-- `lem:majority`, paper-v2 app_circuit.tex at f8b6d4a6. A gadget circuit with 33 inputs
computes their majority with at most 5544 gates and depth at most 84. The function `majority 33`
tests whether at least 17 of the inputs are true. The two constant wires carry zero and one. -/
def lem_majority : Prop :=
  ∃ C : NandCircuit 33 1, C.size ≤ 5544 ∧ C.depth ≤ 84 ∧
    ∀ x : Fin 33 → Bool, C.eval x 0 = majority 33 x

end LevelledHE.Statements

end
