module

public import LevelledHE.Lib.GInfraAlt.LevelledEvalKeyMachine
public import LevelledHE.Lib.GInfraAlt.LevelledOperands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-! # Translate the ordered nodes and packed key to the controller's input words -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G Cslib Turing.MultiTapeTM ComputableInPolyTime
open P2 (BooleanCircuit)
open GSecurityAlt (LevelledControlNode encLevelledControlNode levelledPlanNode)

def pointSlice (payload : List Bool) (start width : ℕ) : List Bool :=
  (List.range width).map fun k => payload[start + k]?.getD false

private theorem pointSlice_polyTime :
    ComputableInPolyTime (fun x : List Bool × ℕ × ℕ => pointSlice x.1 x.2.1 x.2.2)
      (encProd encBits (encProd encUnary encUnary)) encBits := by
  let e := encProd encBits (encProd encUnary encUnary)
  have hx := fst e encUnary
  have hk := snd e encUnary
  have hread := bitsGetDWithInput hx.fst' (unary_add' hx.snd'.fst' hk) false
  exact listToBits.comp (mapWithInput
    (f := fun (x : List Bool × ℕ × ℕ) k => x.1.getD (x.2.1 + k) false)
    (range.comp (snd encBits (encProd encUnary encUnary)).snd') hread)

theorem pointSlice_eq (payload : List Bool) (start width : ℕ) :
    pointSlice payload start width = List.ofFn (fun k : Fin width => payload[start + k.val]?.getD false) := by
  rw [pointSlice, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

def rawPairWord (port : EvalKeyPort) (i : ℕ) : List Bool :=
  let width := port.2.2.1
  let payload := port.2.2.2.2.2
  let start := 2 * width * i
  pointSlice payload start width ++ pointSlice payload (start + width) width

theorem rawPairWord_polyTime :
    ComputableInPolyTime (fun x : EvalKeyPort × ℕ => rawPairWord x.1 x.2)
      (encProd encEvalKeyPort encUnary) encBits := by
  have hp := fst encEvalKeyPort encUnary
  have hi := snd encEvalKeyPort encUnary
  have hw := hp.snd'.snd'.fst'
  have hpay := hp.snd'.snd'.snd'.snd'.snd'
  have hs := unary_mul' (unary_mul' (const 2) hw) hi
  exact bitsAppend (pointSlice_polyTime.comp (hpay.prod (hs.prod hw)))
    (pointSlice_polyTime.comp (hpay.prod ((unary_add' hs hw).prod hw)))

theorem rawPairWord_eq (port : EvalKeyPort) (i : ℕ) :
    rawPairWord port i = P2.rawPointPairWord (port.pointPair i) := by
  simp [rawPairWord, P2.rawPointPairWord, EvalKeyPort.pointPair, pointSlice_eq]

def normalizeOperand (port : EvalKeyPort) (word : List Bool) : List Bool :=
  let width := port.2.2.1
  let origin := pointSlice port.2.2.2.2.2 0 width
  if word.length = 2 * width then word else origin ++ origin

private theorem normalizeOperand_polyTime :
    ComputableInPolyTime (fun x : EvalKeyPort × List Bool => normalizeOperand x.1 x.2)
      (encProd encEvalKeyPort encBits) encBits := by
  have hp := fst encEvalKeyPort encBits
  have hw := hp.snd'.snd'.fst'
  have hword := snd encEvalKeyPort encBits
  have hpay := hp.snd'.snd'.snd'.snd'.snd'
  have ho := pointSlice_polyTime.comp (hpay.prod ((const 0).prod hw))
  refine ((decide_eq' (length_bits.comp hword) (unary_mul' (const 2) hw)).ite'
    hword (bitsAppend ho ho)).of_enc_eq ?_
  intro x
  simp only [normalizeOperand, Function.comp_apply, decide_eq_true_eq]

private theorem encode_readOperand (width : ℕ) (word : List Bool)
    (h : word.length = 2 * width) :
    (List.ofFn fun k : Fin width => word[k.val]?.getD false) ++
      (List.ofFn fun k : Fin width => word[width + k.val]?.getD false) = word := by
  apply List.ext_getElem
  · simpa only [List.length_append, List.length_ofFn, two_mul] using h.symm
  · intro i hi hi'
    by_cases hleft : i < width
    · rw [List.getElem_append_left (by simpa using hleft)]
      simp [List.getElem?_eq_getElem hi']
    · rw [List.getElem_append_right (by simpa using Nat.ge_of_not_lt hleft)]
      have hs : width + (i - width) = i := Nat.add_sub_of_le (Nat.ge_of_not_lt hleft)
      simp [hs, List.getElem?_eq_getElem hi']

theorem normalizeOperand_eq (port : EvalKeyPort) (word : List Bool) :
    normalizeOperand port word =
      P2.rawPointPairWord (P2.readLevelledInput (port.pointPair 0).1 word) := by
  by_cases h : word.length = 2 * port.2.2.1
  · simpa only [normalizeOperand, P2.rawPointPairWord, P2.readLevelledInput,
      P2.decodePointPair, h, ite_true, Option.getD_some] using (encode_readOperand _ word h).symm
  · simp only [normalizeOperand, P2.rawPointPairWord, P2.readLevelledInput,
      P2.decodePointPair, h, ite_false, Option.getD_none, EvalKeyPort.pointPair, Nat.mul_zero, Nat.zero_add,
      pointSlice_eq]

abbrev PlanNodeInput := ℕ × EvalKeyPort × RawNandCode × List NodeCoord × List (List Bool)
abbrev encPlanNodeInput : PlanNodeInput ↪ List Bool :=
  encProd encUnary (encProd encEvalKeyPort (encProd encRawNandCode
    (encProd (encList encNodeCoord) (encList encBits))))

def rawPlanNode (x : PlanNodeInput) (node : NodeCoord) : LevelledControlNode :=
  let J := x.1
  let port := x.2.1
  let L := port.2.2.2.1
  let code := x.2.2.1
  let nodes := x.2.2.2.1
  let inputs := x.2.2.2.2
  if node.1 = 0 then
    some (.inl (normalizeOperand port (inputs[node.2]?.getD [])))
  else if node.1 - 1 < L then
    let pairs := (List.range J).map fun j => rawPairWord port (L + 1 + (node.1 - 1) * J + j)
    some (.inr (pairs, rawLevelledOperands code nodes node))
  else none

theorem rawPlanNode_polyTime :
    ComputableInPolyTime (fun x : PlanNodeInput × NodeCoord => rawPlanNode x.1 x.2)
      (encProd encPlanNodeInput encNodeCoord) encLevelledControlNode := by
  let e := encProd encPlanNodeInput encNodeCoord
  let payload := encProd (encList encBits) encLevelledOperands
  let nodeWord := encSum encBits payload
  have hx := fst encPlanNodeInput encNodeCoord
  have hu := snd encPlanNodeInput encNodeCoord
  have hp := hx.snd'.fst'
  have hL := hp.snd'.snd'.snd'.fst'
  have hj := hx.fst'
  have hprev := unary_sub' hu.fst' (const 1)
  have hinput := listGetDWithInput hx.snd'.snd'.snd'.snd' hu.snd' []
  have hsome : ComputableInPolyTime some nodeWord encLevelledControlNode :=
    (bitsCons (const true) (encoding_comp (id' (encIn := nodeWord)))).of_enc_eq fun _ => rfl
  have hfirst := hsome.comp ((sumInl encBits payload).comp
    (normalizeOperand_polyTime.comp (hp.prod hinput)))
  have hy := fst e encUnary
  have hk := snd e encUnary
  have hbase := unary_add' (unary_add' hL (const 1)) (unary_mul' hprev hj)
  have hpairs := mapWithInput
    (f := fun (x : PlanNodeInput × NodeCoord) j =>
      rawPairWord x.1.2.1 (x.1.2.1.2.2.2.1 + 1 + (x.2.1 - 1) * x.1.1 + j))
    (range.comp hj) (rawPairWord_polyTime.comp ((hp.comp hy).prod
      (unary_add' (hbase.comp hy) hk)))
  have hoperands := rawLevelledOperands_polyTime.comp
    (hx.snd'.snd'.fst'.prod (hx.snd'.snd'.snd'.fst'.prod hu))
  have hgate := hsome.comp ((sumInr encBits payload).comp (hpairs.prod hoperands))
  refine ((decide_eq' hu.fst' (const 0)).ite' hfirst
    ((unary_lt' hprev hL).ite' hgate (const none))).of_enc_eq ?_
  intro x
  simp only [rawPlanNode, Function.comp_apply, decide_eq_true_eq, List.getD_eq_getElem?_getD]

theorem rawPlanNode_eq (p : Params) (C : BooleanCircuit) (port : EvalKeyPort)
    (inputs : List (List Bool)) (node : G.LevelledNode C) :
    rawPlanNode (p.dictionaryList.length, port, (C.1, C.2.code),
      rawLevelledNodes port.2.2.2.1 (C.1, C.2.code), inputs) (nodeCoord C node) =
      levelledPlanNode p C (port.toRaw p.dictionaryList.length).data inputs node := by
  simp only [rawPlanNode, levelledPlanNode, nodeCoord, EvalKeyPort.toRaw]
  by_cases hz : node.1 = 0
  · simp only [hz, ite_true, normalizeOperand_eq, Fin.val_zero]
  · simp only [hz, ite_false]
    by_cases hl : node.1 - 1 < port.2.2.2.1
    · erw [ite_eq_left hl, dite_eq_left hl]
      have ho := rawLevelledOperands_eq C port.2.2.2.1 node
      simp only [nodeCoord] at ho
      rw [ho]
      simp only [rawPairWord_eq, List.ofFn_eq_map,
        ← List.map_coe_finRange_eq_range (n := p.dictionaryList.length), List.map_map, Function.comp_def]
      rfl
    · erw [ite_eq_right hl, dite_eq_right hl]

end LevelledHE.Lib.GInfraAlt
end
