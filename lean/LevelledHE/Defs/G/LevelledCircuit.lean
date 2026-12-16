module

public import LevelledHE.Defs.P2.LevelledCircuit

/-! # The output-cone circuit in `cons:g-levelled` -/

@[expose] public section

namespace LevelledHE.G

open Cslib.Circuits

/-- A node is the copy of an original wire at its assigned level. -/
abbrev LevelledNode := P2.LevelledNode

/-- Levelize the output cone, including the chains shared by consumers and the extension to
the depth bound. Keep live inputs and live gates. Nodes are ordered by level and then by
original wire number. -/
def levelledNodes (C : P2.BooleanCircuit) (L : ℕ) : List (LevelledNode C) :=
  let live := P2.levelledLiveWires C
  (P2.levelledNodes C L).filter fun u => live.contains u.2.toNat

/-- The position of the output node at the public depth bound. -/
def levelledOutputIndex (C : P2.BooleanCircuit) (L : ℕ) : ℕ :=
  P2.levelledNodeIndex C (levelledNodes C L) (P2.levelledOutput C L)

/-- The circuit used by `lem:lane-votes-generic`. An initial node becomes a unary identity
on its fixed input singleton. Later nodes draw votes from the preceding stage bundles. -/
def levelledVoteCircuit (C : P2.BooleanCircuit) (L : ℕ) :
    Option (Circuit P2.levelledVoteSignature C.1 1) :=
  let nodes := levelledNodes C L
  let gates := nodes.map fun node =>
    if node.1 = 0 then
      (P2.LevelledVoteGate.identity, [node.2.toNat])
    else
      let op := match nodeType C.2 node.2 node.1 with
        | .ident => P2.LevelledVoteGate.identity
        | .nand => P2.LevelledVoteGate.nand
      (op, (P2.levelledOperandNodes C node).map fun operand =>
        C.1 + P2.levelledNodeIndex C nodes operand)
  Circuit.ofCode C.1 1 (gates, [C.1 + levelledOutputIndex C L])

end LevelledHE.G
