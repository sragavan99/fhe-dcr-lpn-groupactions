module

public import LevelledHE.Defs.P2.LevelledCircuit
public import LevelledHE.Defs.P2.ClosedLane

/-!
# The levelled evaluator and its gate history

Paper-v2 p2_levelled.tex at f625dadd, `cons:p2-levelled` and the setting of
`lem:p2-initial-bundle` and `lem:p2-lanes`. All initial, NAND and identity bundles are built
by the same procedure that produces the ciphertext. Each lane runs on a disjoint fresh
register. Records of previous gates contain their controller outcomes and ordered bundles, including gates in the current layer that have already finished.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Circuits Cslib.Probability

namespace Program

/-- Attach the program's chronological controller record to its output. Coin draws in the
evaluator are H followed by computational-basis measurement and appear in the same record. -/
def recordOutcomes {b width n : ℕ} {α : Type} :
    Program b width n α → Program b width n (List Bool × α)
  | .done output => pure ([], output)
  | .gate code valid next => .gate code valid (recordOutcomes next)
  | .measure wire next =>
    .measure wire fun bit => (fun result => (bit :: result.1, result.2)) <$>
      recordOutcomes (next bit)
  | .primitive code wires next =>
    .primitive code wires fun bits => (fun result => (List.ofFn bits ++ result.1, result.2)) <$>
      recordOutcomes (next bits)

end Program

/-- The maximum lane count at a node at this depth. -/
def levelledSlotCount (p : Params) (L : ℕ) : ℕ := max p.nu (p.nuL L)

/-- The number of fresh qubits reserved for the possible choices of lanes, 201 per operand. -/
def levelledSelectionCapacity (p : Params) (L : ℕ) : ℕ :=
  402 * Nat.log2 (levelledSlotCount p L)

/-- One completed evaluator node. The record includes rejected phase attempts, selections,
fusion outcomes and the rotated measurements of all lanes that were run. -/
structure LevelledStage (p : Params) where
  record : List Bool
  lanes : List (Lane p)
  deriving Inhabited

/-- Select the program for one lane from a node, its operand bundles and the key data.
The temporary default makes the lookup total. A well-formed node order places each needed
operand at an earlier position. -/
def levelledNodeLane (p : Params) (b order width : ℕ) (C : BooleanCircuit)
    (key : RawLevelledEvalKey p width) (nodes : List (LevelledNode C)) (node : LevelledNode C)
    (ciphertexts : List (List Bool)) (prior : List (LevelledStage p)) :
    Program b width (gateLaneQubits p b width (levelledSelectionCapacity p key.transitions.length))
      (Lane p) :=
  let capacity := levelledSelectionCapacity p key.transitions.length
  if node.1 = 0 then
    let pair := readLevelledInput key.origin (ciphertexts[node.2.toNat]?.getD [])
    initialLaneProgramIn p b order width capacity pair key.initial
  else
    match key.transitions[node.1 - 1]? with
    | none => pure (defaultLane key.initial)
    | some transition =>
      let operandBundle := fun (w : Wire C.1 C.2.size) =>
        (prior[levelledNodeIndex C nodes (node.1 - 1, w)]?.getD default).lanes
      let vote := match levelledOperandNodes C node with
        | [(_, left), (_, right)] => GateLaneInput.nand (operandBundle left) (operandBundle right)
        | _ => GateLaneInput.identity (operandBundle node.2)
      gateLaneProgramIn p b order width capacity transition.pairs transition.table vote

/-- Execute the nodes in order and keep their records and bundles. The program will only
visit a lane index below its node's prescribed lane count. The slot count reserves space
for the larger of the delivered and internal bundle widths. -/
def levelledStages (p : Params) (b order width : ℕ) (C : BooleanCircuit)
    (key : RawLevelledEvalKey p width) (ciphertexts : List (List Bool)) :
    Procedure b width (List (LevelledStage p)) :=
  let L := key.transitions.length
  let nodes := levelledNodes C L
  let slots := levelledSlotCount p L
  let slotWidth := gateLaneQubits p b width (levelledSelectionCapacity p L)
  ⟨(nodes.length * slots) * slotWidth,
    (List.finRange nodes.length).foldlM (fun prior u => do
      let node := nodes.get u
      let out ← Program.recordOutcomes <|
        (List.range (levelledLaneCount p C L node)).mapM fun i =>
          if hi : i < slots then
            let j := finProdFinEquiv (u, (⟨i, hi⟩ : Fin slots))
            (levelledNodeLane p b order width C key nodes node ciphertexts prior).rewire
              (blockWires j)
          else pure (defaultLane key.initial)
      pure (prior ++ [⟨out.1, out.2⟩])) []⟩

/-- Select the delivered lanes from the completed stages. -/
def levelledDelivered {p : Params} (C : BooleanCircuit) (L : ℕ)
    (stages : List (LevelledStage p)) : List (Lane p) :=
  let nodes := levelledNodes C L
  (stages[levelledNodeIndex C nodes (levelledOutput C L)]?.getD default).lanes

/-- The ordinary evaluator after reading the public fields and checking arity and depth, with
the specified zero word for malformed inputs. -/
def levelledEvalWithDescription (p : Params) (desc : RawActionDescription)
    (evalKey : List Bool) (C : Option BooleanCircuit) (ciphertexts : List (List Bool)) :
    Procedure p.kappa desc.pointBits (List Bool) :=
  match decodeLevelledEvalKey p desc.pointBits evalKey, C with
  | some key, some circuit =>
    if circuit.depth ≤ key.transitions.length ∧ circuit.1 = ciphertexts.length then
      let stages := levelledStages p p.kappa desc.order desc.pointBits circuit key ciphertexts
      ⟨stages.qubits, (bundleWord ∘ levelledDelivered circuit key.transitions.length) <$>
        stages.program⟩
    else ⟨0, pure (levelledEvalFallback p)⟩
  | _, _ => ⟨0, pure (levelledEvalFallback p)⟩

/-- Total raw evaluator construction. Its point-register width is computed from the input
description. Totalisation (L44). On the ordinary branch a malformed public description gives
the fixed-width zero word. Such descriptions are outside the paper's declared inputs. Every
game and correctness statement uses the designated public description. -/
def levelledEvalRaw (p : Params) (pp evalKey : List Bool) (C : Option BooleanCircuit)
    (ciphertexts : List (List Bool)) : Σ width, Procedure p.kappa width (List Bool) :=
  if SetupTests p then
    match decodeActionDescription p.kappa pp with
    | none => ⟨0, ⟨0, pure (levelledEvalFallback p)⟩⟩
    | some desc => ⟨desc.pointBits, levelledEvalWithDescription p desc evalKey C ciphertexts⟩
  else ⟨0, ⟨0, pure (levelledClearEval C ciphertexts)⟩⟩

/-- The Eval procedure at the designated description. The raw program is retyped at the designated
point width. The raw controller work certificates do not compute this semantic description. -/
def levelledEval (p : Params) (D : GroupAction p.kappa) (pp evalKey : List Bool)
    (C : Option BooleanCircuit) (ciphertexts : List (List Bool)) :
    Procedure p.kappa D.pointBits (List Bool) :=
  if SetupTests p then
    let raw := levelledEvalRaw p pp evalKey C ciphertexts
    if fit : raw.1 = D.pointBits then
      fit ▸ raw.2
    else ⟨0, pure (levelledEvalFallback p)⟩
  else ⟨0, pure (levelledClearEval C ciphertexts)⟩

/-- `cons:p2-levelled`, paper-v2 p2_levelled.tex at f625dadd. The uniform classical algorithms
and the procedure built by Eval use the parameters fixed by the noise exponent and template.
They branch on the parameter tests. -/
noncomputable def levelledScheme (F : ActionFamily) (δ α : ℚ) : QuantumLevelledScheme where
  setup lam := let p := params δ α lam; ⟨p.kappa, F.description p.kappa p.kappa_pos⟩
  keyGen pp lam L := (fun k => ⟨k.1, k.2.1, k.2.2⟩) <$>
    levelledKeyGen F.actMachine (params δ α lam) L pp
  encrypt pp lam pk bit := levelledEnc F.actMachine (params δ α lam) pp pk bit
  decrypt pp lam sk ct := levelledDec (params δ α lam) pp sk ct
  evaluate pp lam evalKey C ciphertexts :=
    let p := params δ α lam
    levelledEval p (F.description p.kappa p.kappa_pos) pp evalKey C ciphertexts

/-- Each raw input pair has the special initial tag. Each computed lane carries its layer,
which fixes the LPN key used to read it. -/
abbrev LevelledTaggedLane (p : Params) (width : ℕ) := RawPointPair width ⊕ (ℕ × Lane p)

/-- Fixed lane counts indexed by positions in the evaluator schedule. -/
def levelledStageCount (p : Params) (C : BooleanCircuit) (L : ℕ)
    (u : Fin (levelledNodes C L).length) : ℕ :=
  levelledLaneCount p C L ((levelledNodes C L).get u)

/-- Interpret a stage runner's output as a trace for `lem:lane-votes-generic`.
All gate records and lane vectors are retained in their evaluation order. -/
def levelledTaggedTrace (p : Params) (C : BooleanCircuit) (L width : ℕ) (initial : AngleTable p)
    (stages : List (LevelledStage p)) :
    LaneVotes.Trace (levelledStageCount p C L) (LevelledTaggedLane p width) (List Bool) :=
  ⟨[], fun u =>
    let node := (levelledNodes C L).get u
    let stage := stages[u.val]?.getD default
    (stage.record, fun i => .inr (node.1, stage.lanes[i.val]?.getD (defaultLane initial)))⟩

/-- Convert a generated evaluation key to the raw fixed-width field data. -/
def LevelledKeyDraw.rawEvalKey {p : Params} {L : ℕ} (key : LevelledKeyDraw p L) (width : ℕ) :
    RawLevelledEvalKey p width :=
  let bits := fun (word : List Bool) (i : Fin width) => word[i.val]?.getD false
  ⟨bits key.pk.origin, key.initial.table, List.ofFn fun i =>
    let t := (key.transitions i).publicKey
    ⟨bits t.shiftPoint, fun j => (bits (t.pairs j).1, bits (t.pairs j).2), t.table⟩⟩

/-- Per-bit correctness of a tagged lane on a fixed key and described action. -/
def levelledTaggedCorrect {p : Params} {L : ℕ} (D : GroupAction p.kappa)
    (key : LevelledKeyDraw p L) (lane : LevelledTaggedLane p D.pointBits) (bit : Bool) : Prop :=
  match lane with
  | .inl raw =>
    ∃ pair : PointPair D.Point, encodePointPair D pair = raw ∧
      HasHiddenShift D pair ((key.initialSecret : D.Group) + (bitNat bit : D.Group))
  | .inr (layer, inner) =>
    ∃ h : layer < L + 1, inner.read (key.lpnKeys ⟨layer, h⟩) = bit

end LevelledHE.P2

end
