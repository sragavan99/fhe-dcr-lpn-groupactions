module

public import LevelledHE.Defs.Levelled
public import LevelledHE.Defs.SE.SchemeCircuit

@[expose] public section

namespace LevelledHE.SE

open Cslib.Circuits

/-- Visit exactly the NAND and identity gates in the output cone. In a straight-line program,
every gate's operands precede it, so program order always takes the earliest unnumbered ready gate
in the cone. The evaluator appends one output identity after these gates. -/
def closedSchedule {m : ℕ} (C : SchemeCircuit m) :
    List (Fin C.size × NodeType × List (Wire m C.size)) :=
  let gates := List.finRange C.size
  let needed := gates.foldr (fun g wires =>
    if Wire.gate g ∈ wires then List.ofFn (C.program.lines g).wires ++ wires else wires)
    [C.outputs 0]
  gates.filterMap fun g =>
    if Wire.gate g ∈ needed then
      match C.program.lines g with
      | ⟨.nand, wires⟩ => some (g, .nand, [wires 0, wires 1])
      | ⟨.ident, wires⟩ => some (g, .ident, [wires 0])
      | ⟨.const _, _⟩ => none
    else none

/-- The gate count `σ` in `cons:se-closed`, including the last identity. -/
def closedGateCount {m : ℕ} (C : SchemeCircuit m) : ℕ := (closedSchedule C).length + 1

end LevelledHE.SE

end
