module

public import LevelledHE.Defs.P2.ClosedEval
public import LevelledHE.Defs.P2.LevelledCircuit

/-! # The gate order of the closed evaluator -/

@[expose] public section

namespace LevelledHE.G

open Cslib.Circuits

/-- Closed evaluation converts fresh live inputs, evaluates the live NAND gates, and
finishes with an identity. Wire numbers below `C.size` name wires of the original circuit. -/
inductive ClosedGate where
  | initial (wire : ℕ)
  | nand (wire left right : ℕ)
  | identity (wire operand : ℕ)
  deriving DecidableEq

/-- The original output wire for an initial or NAND gate, or the new wire for the identity. -/
def ClosedGate.wire : ClosedGate → ℕ
  | .initial i => i
  | .nand w _ _ | .identity w _ => w

/-- `cons:g-closed`, paper-v3 g_cycle.tex at 42f397fa. One topological order visits the
needed fresh inputs first, then the live NAND gates in program order, then the identity. -/
def closedGates (C : P2.BooleanCircuit) (isFresh : Fin C.1 → Bool) : List ClosedGate :=
  let cone := P2.closedOutputCone C
  let initial := (List.finRange C.1).filterMap fun i =>
    if Wire.input i ∈ cone ∧ isFresh i = true then some (.initial i.val) else none
  let nand := (List.finRange C.2.size).filterMap fun i =>
    if Wire.gate i ∈ cone then
      let line := C.2.program.lines i
      some (.nand (C.1 + i.val) (line.wires 0).toNat (line.wires 1).toNat)
    else none
  initial ++ nand ++ [.identity C.size (C.2.outputs 0).toNat]

/-- A circuit for the generic lane-votes lemma. Initial gates read the corresponding raw
input. For other gates a wire with no producing stage is an already evaluated input. -/
def closedVoteCircuit (C : P2.BooleanCircuit) (isFresh : Fin C.1 → Bool) :
    Option (Circuit P2.levelledVoteSignature C.1 1) :=
  let gates := closedGates C isFresh
  let operand := fun w =>
    let i := gates.findIdx fun gate => gate.wire == w
    if i < gates.length then C.1 + i else w
  let code := gates.map fun
    | .initial w => (P2.LevelledVoteGate.identity, [w])
    | .nand _ l r => (P2.LevelledVoteGate.nand, [operand l, operand r])
    | .identity _ w => (P2.LevelledVoteGate.identity, [operand w])
  Circuit.ofCode C.1 1 (code, [C.1 + gates.length - 1])

end LevelledHE.G
