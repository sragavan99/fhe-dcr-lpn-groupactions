module

public import LevelledHE.Defs.G.LevelledEval
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum

@[expose] public section

namespace LevelledHE.Lib.GSecurityAlt

open G Cslib Turing.MultiTapeTM
open P2 (BooleanCircuit QWord)

/-- The prior bundle positions used by an identity or a NAND. -/
abbrev LevelledOperands := ℕ ⊕ (ℕ × ℕ)

/-- A constant zero lane or one of the initial, identity and NAND lane inputs.
The pair words have already been normalized or read from the evaluation key. -/
abbrev LevelledControlNode := Option (List Bool ⊕ (List (List Bool) × LevelledOperands))

abbrev encLevelledControlNode : LevelledControlNode ↪ List Bool :=
  encOption (encSum encBits (encProd (encList encBits) (encSum encUnary (encProd encUnary encUnary))))

/-- Parsed parameters, register layout, and the nodes in evaluation order. -/
structure LevelledControlData where
  b : ℕ
  width : ℕ
  J : ℕ
  v : ℕ
  order : ℕ
  count : ℕ
  selection : ℕ
  slotWidth : ℕ
  deliveries : ℕ
  outputIndex : ℕ
  nodes : List LevelledControlNode

abbrev LevelledControlFields :=
  ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List LevelledControlNode

def LevelledControlData.fields (x : LevelledControlData) : LevelledControlFields :=
  (x.b, x.width, x.J, x.v, x.order, x.count, x.selection, x.slotWidth, x.deliveries, x.outputIndex, x.nodes)

def LevelledControlData.ofFields : LevelledControlFields → LevelledControlData
  | (b, width, J, v, order, count, selection, slotWidth, deliveries, outputIndex, nodes) =>
    ⟨b, width, J, v, order, count, selection, slotWidth, deliveries, outputIndex, nodes⟩

abbrev encLevelledControlFields : LevelledControlFields ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary (encProd encNat
    (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary
      (encList encLevelledControlNode))))))))))

def encLevelledControlData : LevelledControlData ↪ List Bool :=
  (⟨LevelledControlData.fields, fun _ _ h =>
    congrArg LevelledControlData.ofFields h⟩ : LevelledControlData ↪ LevelledControlFields).trans
      encLevelledControlFields

/-- A malformed input returns its fixed fallback word without allocating a lane block. -/
abbrev LevelledControlPlan := List Bool ⊕ LevelledControlData

abbrev encLevelledControlPlan : LevelledControlPlan ↪ List Bool :=
  encSum encBits encLevelledControlData

def levelledPlanNode (p : Params) (C : BooleanCircuit) {L width : ℕ}
    (key : LevelledKeyData L p.dictionaryList.length (QWord width))
    (inputs : List (List Bool)) (node : LevelledNode C) : LevelledControlNode :=
  if node.1 = 0 then
    some (.inl (P2.rawPointPairWord
      (P2.readLevelledInput (key.levels 0).1 (inputs[node.2.toNat]?.getD []))))
  else if h : node.1 - 1 < L then
    let nodes := levelledNodes C L
    let index := P2.levelledNodeIndex C nodes
    let operands := match P2.levelledOperandNodes C node with
      | [left, right] => Sum.inr (index left, index right)
      | _ => Sum.inl (index (node.1 - 1, node.2))
    some (.inr (List.ofFn fun j => P2.rawPointPairWord (key.pairs ⟨node.1 - 1, h⟩ j), operands))
  else none

def levelledPlanData (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width))
    (inputs : List (List Bool)) : LevelledControlData :=
  let nodes := levelledNodes C L
  let selection := levelledSelectionBits p nodes.length
  ⟨p.b, width, p.J, p.v, order, p.nuIn nodes.length, selection,
    evalLaneQubits p.grid width p.J p.v selection, p.nu, levelledOutputIndex C L,
    nodes.map (levelledPlanNode p C key inputs)⟩

end LevelledHE.Lib.GSecurityAlt

end
