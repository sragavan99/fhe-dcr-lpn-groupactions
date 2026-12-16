module

public import LevelledHE.Defs.P2.LevelledKeys
public import LevelledHE.Defs.P2.Scheme

/-!
# Output-cone levelization

Paper-v2 p2_levelled.tex at f625dadd, `cons:p2-levelled` and the setting of
`lem:p2-lanes`. Nodes are listed by increasing layer, then in the original wire order.
An input starts at layer zero, and a NAND wire starts at its gate depth. Each added
identity is indexed by its original wire and layer, so every consumer shares the same
chain for that wire.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Circuits

/-- The original wire of a levelized node carries the same Boolean value at every layer of its
chain. -/
abbrev LevelledNode (C : BooleanCircuit) := ℕ × Wire C.1 C.2.size

/-- The live wire numbers are collected from the output, visiting the original gates backwards
once. A gate contributes both its operands exactly when the gate is already known to be live. -/
def levelledLiveWires (C : BooleanCircuit) : List ℕ :=
  (List.finRange C.2.size).reverse.foldl (fun live i =>
    if live.contains (C.1 + i.val) then
      live ++ (C.2.program.lines i).code.2
    else live) [(outWire C.2).toNat]

/-- The highest live consumer layer of each wire, computed from the original NAND gates. -/
def levelledTopConsumer (C : BooleanCircuit) (live : List ℕ)
    (w : Wire C.1 C.2.size) : ℕ :=
  (List.finRange C.2.size).foldl (fun highest i =>
    let consumes := ((C.2.program.lines i).code.2).contains w.toNat
    if live.contains (C.1 + i.val) && consumes then
      max highest (layerOf C.2 (.gate i))
    else highest) 0

/-- The input and live NAND nodes, their shared identity chains through the highest consumer,
and the output's extension to depth `L`. -/
def levelledNodes (C : BooleanCircuit) (L : ℕ) : List (LevelledNode C) :=
  let live := levelledLiveWires C
  (List.range (L + 1)).flatMap fun k =>
    (wireList C.2).filterMap fun w =>
      let start := layerOf C.2 w
      let kept := match w with
        | .input _ => true
        | .gate _ => live.contains w.toNat
      if kept &&
          (k == start || (decide (start < k) &&
            (decide (k < levelledTopConsumer C live w) || w.toNat == (outWire C.2).toNat))) then
        some (k, w)
      else none

/-- Positions shared by the evaluator and the trace. The out-of-range position is the length of
the schedule; it is used only if a lookup fails. -/
def levelledNodeIndex (C : BooleanCircuit) (nodes : List (LevelledNode C))
    (node : LevelledNode C) : ℕ :=
  nodes.findIdx fun u => u.1 == node.1 && u.2.toNat == node.2.toNat

/-- The delivered bundle belongs to the output wire at the public depth bound. -/
def levelledOutput (C : BooleanCircuit) (L : ℕ) : LevelledNode C :=
  (L, outWire C.2)

/-- The lane count is fixed before evaluation. -/
def levelledLaneCount (p : Params) (C : BooleanCircuit) (L : ℕ) (node : LevelledNode C) : ℕ :=
  if node.1 = L ∧ node.2.toNat = (outWire C.2).toNat then p.nu else p.nuL L

/-- The operands of a positive-layer node are one layer below it. -/
def levelledOperandNodes (C : BooleanCircuit) (node : LevelledNode C) : List (LevelledNode C) :=
  (operandWires C.2 node.2 node.1).map fun w => (node.1 - 1, w)

/-- Initial bundle gates and the inserted identity gates have one operand. -/
inductive LevelledVoteGate where
  | identity
  | nand

/-- The signature of the circuit on which the lane-votes lemma is applied. -/
abbrev levelledVoteSignature : Signature where
  Op := LevelledVoteGate
  Arity
    | .identity => 1
    | .nand => 2

/-- The Boolean interpretation for the lane-votes circuit. -/
def levelledVoteInterpretation : Interpretation levelledVoteSignature Bool
  | .identity, args => args 0
  | .nand, args => !(args 0 && args 1)

/-- The evaluator's schedule as a circuit with an initial bundle gate for every input. A NAND
or identity gate reads the earlier bundle positions used by the actual evaluator. -/
def levelledVoteCircuit (C : BooleanCircuit) (L : ℕ) :
    Option (Circuit levelledVoteSignature C.1 1) :=
  let nodes := levelledNodes C L
  let gates := nodes.map fun node =>
    if node.1 = 0 then
      (LevelledVoteGate.identity, [node.2.toNat])
    else
      let op := match nodeType C.2 node.2 node.1 with
        | .ident => LevelledVoteGate.identity
        | .nand => LevelledVoteGate.nand
      (op, (levelledOperandNodes C node).map fun operand =>
        C.1 + levelledNodeIndex C nodes operand)
  Circuit.ofCode C.1 1 (gates, [C.1 + levelledNodeIndex C nodes (levelledOutput C L)])

/-- Clear evaluation on a parsed one-output NAND circuit of matching arity. -/
def levelledClearEval (circuit : Option BooleanCircuit) (ciphertexts : List (List Bool)) :
    List Bool :=
  match circuit with
  | none => [false]
  | some C =>
    if C.1 = ciphertexts.length then
      [C.eval fun i => readClearBit (ciphertexts[i.val]?.getD [])]
    else [false]

/-- A transition's width preceding its angle-table word. -/
def levelledTransitionPointWidth (p : Params) (width : ℕ) : ℕ :=
  width + 2 * width * p.dictionaryList.length

/-- The number of bits of the angle table, with one direction vector and label per row. -/
def levelledAngleWidth (p : Params) : ℕ := p.tableRows * (p.n + 1)

/-- The fields of a formatted evaluation key. Every point word is accepted by its length. -/
structure RawLevelledEvalKey (p : Params) (width : ℕ) where
  origin : Fin width → Bool
  initial : AngleTable p
  transitions : List (LevelledTransition p (Fin width → Bool))

/-- Decode a transition's shift-point word, pairs and angle table. -/
def decodeLevelledTransition (p : Params) (width : ℕ) (word : List Bool) :
    Option (LevelledTransition p (Fin width → Bool)) := do
  let pointEnd := levelledTransitionPointWidth p width
  let pairs ← decodePairTable p width ((word.take pointEnd).drop width)
  let table ← decodeAngleTable p (word.drop pointEnd)
  pure ⟨fun i => word[i.val]?.getD false, pairs, table⟩

/-- The origin and initial table have fixed widths. The number of complete transition blocks
after them is the depth bound. A block with nonzero length is needed to carry that count. -/
def decodeLevelledEvalKey (p : Params) (width : ℕ) (word : List Bool) :
    Option (RawLevelledEvalKey p width) := do
  let header := width + levelledAngleWidth p
  let block := levelledTransitionPointWidth p width + levelledAngleWidth p
  if word.length < header ∨ block = 0 ∨ (word.length - header) % block ≠ 0 then none
  else
    let initial ← decodeAngleTable p ((word.take header).drop width)
    let transitions ← (List.range ((word.length - header) / block)).mapM fun i =>
      decodeLevelledTransition p width ((word.drop (header + i * block)).take block)
    pure ⟨fun i => word[i.val]?.getD false, initial, transitions⟩

/-- Normalize a fresh input word by width. An ill-sized word represents the origin paired
with itself, while well-sized words are passed to the lane procedure without membership tests. -/
def readLevelledInput {width : ℕ} (origin : Fin width → Bool) (word : List Bool) :
    RawPointPair width :=
  (decodePointPair width word).getD (origin, origin)

/-- The delivered width, including the clear branch. It is independent of `L` and the circuit. -/
def levelledOutputWidth (p : Params) : ℕ :=
  if SetupTests p then p.nu * laneWidth p else 1

/-- The fixed-width ordinary fallback for bad evaluation keys, invalid circuits and arity
or depth mismatches. -/
def levelledEvalFallback (p : Params) : List Bool :=
  List.replicate (p.nu * laneWidth p) false

end LevelledHE.P2

end
