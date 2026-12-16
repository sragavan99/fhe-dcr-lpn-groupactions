module

public import LevelledHE.Lib.GInfraAlt.LevelledNodeMachine
public import LevelledHE.Lib.GSecurityAlt.LevelledControlPlan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-! # Operand bundle indices for the levelled controller -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open P2 (BooleanCircuit)
open GSecurityAlt (LevelledOperands)

def rawNodeIndex (nodes : List NodeCoord) (layer wire : ℕ) : ℕ :=
  nodes.findIdx fun u => u.1 == layer && u.2 == wire

theorem rawNodeIndex_polyTime :
    ComputableInPolyTime (fun x : List NodeCoord × ℕ × ℕ => rawNodeIndex x.1 x.2.1 x.2.2)
      (encProd (encList encNodeCoord) (encProd encUnary encNat)) encUnary := by
  let e := encProd (encList encNodeCoord) (encProd encUnary encNat)
  have hx := (fst e encNodeCoord).snd'
  have hu := snd e encNodeCoord
  exact findIdxWithInput (pred := fun x u => u.1 == x.2.1 && u.2 == x.2.2)
    (fst (encList encNodeCoord) (encProd encUnary encNat))
    (bool_and' (beq hu.fst' hx.fst') (beq (unary_to_binary.comp hu.snd') hx.snd'))

theorem rawNodeIndex_eq (C : BooleanCircuit) (nodes : List (G.LevelledNode C))
    (node : G.LevelledNode C) :
    rawNodeIndex (nodes.map (nodeCoord C)) node.1 node.2.toNat =
      P2.levelledNodeIndex C nodes node := by
  rw [rawNodeIndex, List.findIdx_map]
  rfl

def rawOperandWires (x : RawNandCode) (node : NodeCoord) : List ℕ :=
  if x.1 ≤ node.2 && (rawCone x).1.getD node.2 0 == node.1 then
    (x.2.1.getD (node.2 - x.1) (.nand, [])).2
  else [node.2]

theorem rawOperandWires_polyTime :
    ComputableInPolyTime (fun x : RawNandCode × NodeCoord => rawOperandWires x.1 x.2)
      (encProd encRawNandCode encNodeCoord) (encList encNat) := by
  have hc := fst encRawNandCode encNodeCoord
  have hu := snd encRawNandCode encNodeCoord
  have hn := hc.fst'
  have hw := hu.snd'
  have hd := listGetDWithInput (rawCone_polyTime.comp hc).fst' hw 0
  have hargs := (listGetDWithInput hc.snd'.fst' (unary_sub' hw hn) (.nand, [])).snd'
  exact (bool_and' (unary_le' hn hw) (beq hd hu.fst')).ite'
    hargs (cons' (unary_to_binary.comp hw) (const []))

theorem rawOperandWires_eq (C : BooleanCircuit) (node : G.LevelledNode C) :
    rawOperandWires (C.1, C.2.code) (nodeCoord C node) =
      (operandWires C.2 node.2 node.1).map Wire.toNat := by
  obtain ⟨k, w⟩ := node
  simp only [rawOperandWires, nodeCoord, rawDepthTable_at]
  cases w with
  | input i =>
    have hi : ¬ C.1 ≤ i.val := Nat.not_le_of_lt i.isLt
    simp [Wire.toNat, hi, operandWires]
  | gate i =>
    change (if decide (C.1 ≤ C.1 + i.val) && layerOf C.2 (.gate i) == k then
      (C.2.code.1.getD ((C.1 + i.val) - C.1) (.nand, [])).2 else [C.1 + i.val]) = _
    simp only [Nat.le_add_right, decide_true, Bool.true_and, operandWires,
      Nat.add_sub_cancel_left, beq_iff_eq]
    split
    · have h := C.2.program.getD_code i (.nand, [])
      change (C.2.program.code.getD i.val (.nand, [])).2 = _
      rw [h]
      simp [Line.code, List.ofFn_succ]
    · rfl

def rawLevelledOperands (x : RawNandCode) (nodes : List NodeCoord)
    (node : NodeCoord) : LevelledOperands :=
  let index := rawNodeIndex nodes (node.1 - 1)
  let operands := rawOperandWires x node
  if operands.length = 2 then .inr (index (operands.getD 0 0), index (operands.getD 1 0))
  else .inl (index node.2)

abbrev encLevelledOperands : LevelledOperands ↪ List Bool :=
  encSum encUnary (encProd encUnary encUnary)

theorem rawLevelledOperands_polyTime :
    ComputableInPolyTime
      (fun x : RawNandCode × List NodeCoord × NodeCoord => rawLevelledOperands x.1 x.2.1 x.2.2)
      (encProd encRawNandCode (encProd (encList encNodeCoord) encNodeCoord)) encLevelledOperands := by
  let e := encProd encRawNandCode (encProd (encList encNodeCoord) encNodeCoord)
  have hx : ComputableInPolyTime (fun x => x) e e := id'
  have hu := hx.snd'.snd'
  have hargs := rawOperandWires_polyTime.comp (hx.fst'.prod hu)
  have index {wire : RawNandCode × List NodeCoord × NodeCoord → ℕ}
      (hw : ComputableInPolyTime wire e encNat) :=
    rawNodeIndex_polyTime.comp (hx.snd'.fst'.prod ((unary_sub' hu.fst' (const 1)).prod hw))
  have ha := index (listGetDWithInput hargs (const 0) 0)
  have hb := index (listGetDWithInput hargs (const 1) 0)
  have hi := index (unary_to_binary.comp hu.snd')
  refine ((decide_eq' (length_list' hargs) (const 2)).ite'
    ((sumInr encUnary (encProd encUnary encUnary)).comp (ha.prod hb))
    ((sumInl encUnary (encProd encUnary encUnary)).comp hi)).of_enc_eq ?_
  intro x
  simp only [rawLevelledOperands, Function.comp_apply, decide_eq_true_eq]

theorem rawLevelledOperands_eq (C : BooleanCircuit) (L : ℕ) (node : G.LevelledNode C) :
    rawLevelledOperands (C.1, C.2.code) (rawLevelledNodes L (C.1, C.2.code)) (nodeCoord C node) =
      (match P2.levelledOperandNodes C node with
      | [left, right] => .inr (P2.levelledNodeIndex C (G.levelledNodes C L) left,
          P2.levelledNodeIndex C (G.levelledNodes C L) right)
      | _ => .inl (P2.levelledNodeIndex C (G.levelledNodes C L) (node.1 - 1, node.2))) := by
  rw [rawLevelledOperands, rawOperandWires_eq, rawLevelledNodes_eq, P2.levelledOperandNodes]
  generalize he : operandWires C.2 node.2 node.1 = operands
  cases operands with
  | nil => exact congrArg Sum.inl (rawNodeIndex_eq C _ (node.1 - 1, node.2))
  | cons a tail =>
    cases tail with
    | nil => exact congrArg Sum.inl (rawNodeIndex_eq C _ (node.1 - 1, node.2))
    | cons b tail =>
      cases tail with
      | nil =>
        exact congrArg Sum.inr (Prod.ext (rawNodeIndex_eq C _ (node.1 - 1, a))
          (rawNodeIndex_eq C _ (node.1 - 1, b)))
      | cons c tail => exact congrArg Sum.inl (rawNodeIndex_eq C _ (node.1 - 1, node.2))

end LevelledHE.Lib.GInfraAlt
end
