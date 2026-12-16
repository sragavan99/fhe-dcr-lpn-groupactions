module

public import LevelledHE.Lib.GCycleAlt.ClosedOperands
public import LevelledHE.Lib.GCycleAlt.ClosedPlan

@[expose] public section

namespace LevelledHE.Lib.GCycleAlt

open G Cslib Turing.MultiTapeTM ComputableInPolyTime
open P2 (BooleanCircuit)

def ClosedOperandCode.isFresh : ClosedOperandCode → Bool
  | .inl _ => true
  | .inr _ => false

private theorem operandFresh_polyTime :
    ComputableInPolyTime ClosedOperandCode.isFresh encClosedOperandCode encBool := by
  exact (sumElim (const (encIn := encPointWords) true) (const (encIn := encBits) false)).of_enc_eq fun x => by cases x <;> rfl

/-- Retained stages in execution order, normalized inputs in wire order, and the key words. -/
abbrev ClosedEvalPlan := List ClosedGate × List ClosedOperandCode × ClosedEvalWords

abbrev encClosedEvalPlan :=
  encProd (encList encClosedGate) (encProd (encList encClosedOperandCode) encClosedEvalWords)

abbrev ClosedPlanInput := ℕ × ℕ × ClosedEvalWords × BooleanCircuit × List (List Bool)

abbrev encClosedPlanInput :=
  encProd encUnary (encProd encUnary (encProd encClosedEvalWords (encProd BooleanCircuit.enc (encList encBits))))

def assembleClosedEvalPlan (x : ClosedPlanInput) : ClosedEvalPlan :=
  let (width, bundleBits, key, circuit, ciphertexts) := x
  let operands := ciphertexts.map fun word => closedOperandCode (width, bundleBits, key.1, word)
  let gates := closedGates circuit (fun i => (operands.map ClosedOperandCode.isFresh)[i.val]?.getD false)
  (gates, operands, key)

theorem assembleClosedEvalPlan_polyTime :
    ComputableInPolyTime assembleClosedEvalPlan encClosedPlanInput encClosedEvalPlan := by
  have hx := id' (encIn := encClosedPlanInput)
  have hwords := hx.snd'.snd'.fst'
  have hc := hx.snd'.snd'.snd'.fst'
  have hcts := hx.snd'.snd'.snd'.snd'
  have hin := fst encClosedPlanInput encBits
  have hword := snd encClosedPlanInput encBits
  have hnormalize : ComputableInPolyTime
      (fun x : ClosedPlanInput × List Bool => closedOperandCode (x.1.1, x.1.2.1, x.1.2.2.1.1, x.2))
      (encProd encClosedPlanInput encBits) encClosedOperandCode := closedOperandCode_polyTime.comp
    (hin.fst'.prod (hin.snd'.fst'.prod (hin.snd'.snd'.fst'.fst'.prod hword)))
  have hops := mapWithInput (f := fun (x : ClosedPlanInput) word => closedOperandCode (x.1, x.2.1, x.2.2.1.1, word)) hcts hnormalize
  have hfresh := (bits_encList_polyTime encBool).2.comp ((map operandFresh_polyTime).comp hops)
  have hg := closedGates_polyTime.comp (hc.prod hfresh)
  exact (hg.prod (hops.prod hwords)).of_enc_eq fun _ => rfl

/-- The compiled gates use precisely the evaluator's freshness test on the original wires. -/
theorem assembleClosedEvalPlan_gates (p : Params) {count width : ℕ} (key : ClosedEvalKey count width)
    (C : BooleanCircuit) (cts : List (List Bool)) (hArity : C.1 = cts.length) :
    (assembleClosedEvalPlan (width, p.nu * laneWidth p.grid, closedEvalKeyWords key, C, cts)).1 =
      closedGates C (fun i => (closedEvalInput p key (cts[i.val]?.getD [])).isFresh) := by
  unfold assembleClosedEvalPlan
  dsimp only
  congr 1
  funext i
  have hi : i.val < cts.length := hArity ▸ i.isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
    closedEvalKeyWords]
  rw [closedOperandCode_agrees]
  cases closedEvalInput p key cts[i.val] <;> rfl

abbrev ClosedRawPlanInput := ℕ × ℕ × ℕ × List Bool × BooleanCircuit × List (List Bool)

abbrev encClosedRawPlanInput :=
  encProd encUnary (encProd encUnary (encProd encUnary
    (encProd encBits (encProd BooleanCircuit.enc (encList encBits)))))

/-- Assemble the plan after the header has been checked, rejecting malformed key fields
or a circuit with the wrong number of operands. -/
def closedRawEvalPlan (x : ClosedRawPlanInput) : Option ClosedEvalPlan :=
  let (count, width, bundleBits, fields, circuit, ciphertexts) := x
  if circuit.1 = ciphertexts.length then
    (decodeClosedEvalWords (count, width, fields)).map fun key =>
      assembleClosedEvalPlan (width, bundleBits, key, circuit, ciphertexts)
  else none

theorem closedRawEvalPlan_polyTime :
    ComputableInPolyTime closedRawEvalPlan encClosedRawPlanInput (encOption encClosedEvalPlan) := by
  have hx := id' (encIn := encClosedRawPlanInput)
  have htail := hx.snd'.snd'.snd'
  have hfields := decodeClosedEvalWords_polyTime.comp (hx.fst'.prod (hx.snd'.fst'.prod htail.fst'))
  have hc := htail.snd'.fst'
  have hcts := htail.snd'.snd'
  have harity := (Lib.GInfraAlt.circuitRawNandCode_polyTime.comp hc).fst'.decide_eq' (length_list' hcts)
  have ha := fst encClosedRawPlanInput encClosedEvalWords
  have hk := snd encClosedRawPlanInput encClosedEvalWords
  have hfinish := (optionSome encClosedEvalPlan).comp (assembleClosedEvalPlan_polyTime.comp
    (ha.snd'.fst'.prod (ha.snd'.snd'.fst'.prod (hk.prod ha.snd'.snd'.snd'.snd'))))
  have hkey := optionElimWithInput
    (body := fun (x : ClosedRawPlanInput) key => some
      (assembleClosedEvalPlan (x.2.1, x.2.2.1, key, x.2.2.2.2.1, x.2.2.2.2.2)))
    hfields (const none) hfinish
  exact (ite' harity hkey (const none)).of_enc_eq fun x => by
    unfold closedRawEvalPlan
    dsimp only [Function.comp_def]
    by_cases h : x.2.2.2.2.1.1 = x.2.2.2.2.2.length
    · simp only [h, ite_true, decide_true]
      cases decodeClosedEvalWords (x.1, x.2.1, x.2.2.2.1) <;> rfl
    · simp [h]

theorem closedRawEvalPlan_agrees (p : Params) (width : ℕ) (fields : List Bool)
    (C : BooleanCircuit) (cts : List (List Bool)) :
    closedRawEvalPlan (p.dictionaryList.length, width, p.nu * laneWidth p.grid, fields, C, cts) =
      if C.1 = cts.length then
        (decodeClosedEvalFields p.dictionaryList.length width fields).map fun key =>
          assembleClosedEvalPlan (width, p.nu * laneWidth p.grid, closedEvalKeyWords key, C, cts)
      else none := by
  simp only [closedRawEvalPlan]
  rw [decodeClosedEvalWords_agrees, Option.map_map]
  rfl

end LevelledHE.Lib.GCycleAlt

end
