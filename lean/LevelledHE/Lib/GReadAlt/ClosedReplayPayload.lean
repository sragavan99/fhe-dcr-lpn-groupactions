module

public import LevelledHE.Lib.GClosed.EvalReplay
public import LevelledHE.Lib.GReadAlt.NormalizeLane
import LevelledHE.Lib.GSetupAlt.BundleMachine
import LevelledHE.Lib.GSetupAlt.DecMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G Lib.GClosed Lib.GCycleAlt Lib.GSetupAlt

set_option maxHeartbeats 80000
set_option maxRecDepth 4096

abbrev encClosedReplayPlan : ClosedReplayPlan ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encNat encClosedEvalPlan))

abbrev encClosedStageWords : ClosedStageWords ↪ List Bool := encList encLaneWords

private abbrev SplitFields := ℕ × ℕ × ℕ × List Bool
private abbrev encSplitFields : SplitFields ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary encBits))

private def normalizedSlices (x : SplitFields) : LaneWords :=
  (List.range x.2.2.1).map fun i =>
    normalizedLaneWord x.1 ((x.2.2.2.drop (i * x.2.1)).take x.2.1)

private theorem normalizedSlices_polyTime :
    ComputableInPolyTime normalizedSlices encSplitFields encLaneWords := by
  have hx := fst encSplitFields encUnary
  have hi := snd encSplitFields encUnary
  have hw := hx.snd'.fst'
  have hstep := bitsTakeWithInput (bitsDropWithInput hx.snd'.snd'.snd' (unary_mul' hi hw)) hw
  have hn := normalizedLaneWord_polyTime.comp (hx.fst'.prod hstep)
  have h := mapWith hn id' (range.comp (id' (encIn := encSplitFields)).snd'.snd'.fst')
  exact h

private theorem closedSplitBundle_eq (p : Params) (word : List Bool) :
    closedSplitBundle p word = normalizedSlices (p.b, laneWidth (Grid.mk p.b), p.nu, word) := rfl

private theorem normalizedSlices_polyTime_of_fields {γ : Type} {encIn : γ ↪ List Bool}
    {read : γ → LaneWords} {b width count : γ → ℕ} {word : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary) (hw : ComputableInPolyTime width encIn encUnary)
    (hc : ComputableInPolyTime count encIn encUnary) (hd : ComputableInPolyTime word encIn encBits)
    (he : ∀ x, read x = normalizedSlices (b x, width x, count x, word x)) :
    ComputableInPolyTime read encIn encLaneWords :=
  (normalizedSlices_polyTime.comp (hb.prod (hw.prod (hc.prod hd)))).of_enc_eq
    (fun x => congrArg encLaneWords (he x))

theorem closedSplitBundle_polyTime :
    ComputableInPolyTime (fun x : ℕ × List Bool => closedSplitBundle (G.params x.1) x.2)
      (encProd encUnary encBits) encLaneWords := by
  have hb := params_b_unary.comp (fst encUnary encBits)
  have hn := params_nu_unary.comp (fst encUnary encBits)
  have hw := laneWidth_unary.comp hb
  exact normalizedSlices_polyTime_of_fields
    (b := fun x => (G.params x.1).b) (width := fun x => laneWidth (Grid.mk (G.params x.1).b))
    (count := fun x => (G.params x.1).nu) (word := Prod.snd)
    hb hw hn (snd encUnary encBits) (fun x => closedSplitBundle_eq (G.params x.1) x.2)

private theorem closedGateCode_polyTime :
    ComputableInPolyTime GCycleAlt.closedGateCode encClosedGate encClosedGateCode :=
  .of_eq fun _ => rfl

private theorem closedGateWire_polyTime :
    ComputableInPolyTime ClosedGate.wire encClosedGate encNat := by
  refine closedGateCode_polyTime.snd'.fst'.of_enc_eq fun g => ?_
  cases g <;> rfl

private abbrev encPlanWire := encProd encClosedEvalPlan encNat

private theorem operandAt_polyTime : ComputableInPolyTime
    (fun x : ClosedEvalPlan × ℕ => x.1.2.1[x.2]?.getD (.inl x.1.2.2.1))
    encPlanWire encClosedOperandCode := by
  have hplan := fst encClosedEvalPlan encNat
  have hwire := snd encClosedEvalPlan encNat
  have hget := listGetElem?_binary_with hplan.snd'.fst' hwire
  have hunset := (sumInl encPointWords encBits).comp hplan.snd'.snd'.fst'
  exact optionGetDWithInput hget hunset

private abbrev OperandFields := ℕ × ClosedEvalPlan × ClosedStageWords × ℕ
private abbrev encOperandFields : OperandFields ↪ List Bool :=
  encProd encUnary (encProd encClosedEvalPlan (encProd encClosedStageWords encNat))

private theorem closedReplayOperand_eq (p : Params) (plan : ClosedEvalPlan) (prior : ClosedStageWords)
    (wire : ℕ) :
    closedReplayOperand p plan prior wire =
      prior[plan.1.findIdx (fun g => g.wire == wire)]?.getD
        ((plan.2.1[wire]?.getD (.inl plan.2.2.1)).elim (fun _ => []) (closedSplitBundle p)) := by
  unfold closedReplayOperand
  generalize prior[plan.1.findIdx (fun (g : ClosedGate) => g.wire == wire)]? = stored
  cases stored with
  | some x => rfl
  | none =>
    generalize plan.2.1[wire]?.getD (.inl plan.2.2.1) = o
    generalize closedSplitBundle p = decode
    cases o <;> rfl

private theorem closedReplayOperand_polyTime :
    ComputableInPolyTime (fun x : OperandFields => closedReplayOperand (G.params x.1) x.2.1 x.2.2.1 x.2.2.2)
      encOperandFields encLaneWords := by
  have hx := id' (encIn := encOperandFields)
  have hwire := hx.snd'.snd'.snd'
  have hplan := hx.snd'.fst'
  have hprior := hx.snd'.snd'.fst'
  have harg := fst encOperandFields encClosedGate
  have hg := closedGateWire_polyTime.comp (snd encOperandFields encClosedGate)
  have htest := beq hg (hwire.comp harg)
  have hindex := findIdxWithInput (pred := fun x g => g.wire == x.2.2.2) hplan.fst' htest
  have hget := listGetElem?_binary_with hprior (unary_to_binary.comp hindex)
  have ho := operandAt_polyTime.comp (hplan.prod hwire)
  have hsplit := closedSplitBundle_polyTime.comp
    (((fst encOperandFields encBits).fst').prod (snd encOperandFields encBits))
  have hbody : ComputableInPolyTime
      (fun x : OperandFields × List Bool => closedSplitBundle (G.params x.1.1) x.2)
      (encProd encOperandFields encBits) encLaneWords := by
    exact hsplit.of_enc_eq fun _ => by simp only [Function.comp_apply]
  have hnil := const (encIn := encProd encOperandFields encPointWords) (encOut := encLaneWords) []
  have hn := sumElimWithInput (ed := encLaneWords)
    (left := fun (_ : OperandFields) (_ : P2.PointPair (List Bool)) => [])
    (right := fun (x : OperandFields) (word : List Bool) => closedSplitBundle (G.params x.1) word)
    ho hnil hbody
  have h := optionGetDWithInput hget hn
  exact h.of_enc_eq fun x => by
    simp only [Function.comp_apply, closedReplayOperand_eq]

abbrev ClosedPayloadFields := ℕ × ClosedEvalPlan × ClosedStageWords × ClosedGate
abbrev encClosedPayloadFields : ClosedPayloadFields ↪ List Bool :=
  encProd encUnary (encProd encClosedEvalPlan (encProd encClosedStageWords encClosedGate))

private theorem initialPayload_polyTime :
    ComputableInPolyTime (fun x : ClosedEvalPlan × ℕ =>
      (x.1.2.1[x.2]?.getD (.inl x.1.2.2.1)).elim
        (fun pair => some (Sum.inl (pair.1 ++ pair.2) : EvalLaneTracePayload)) (fun _ => none))
      encPlanWire (encOption encEvalLaneTracePayload) := by
  have hword := bitsAppend (fst encBits encBits) (snd encBits encBits)
  have htag := (sumInl encBits (encProd encLaneWords encEvalLaneOperands)).comp hword
  exact ((sumElim ((optionSome encEvalLaneTracePayload).comp htag)
    (const (encIn := encBits) none)).comp operandAt_polyTime)

theorem closedStagePayload_polyTime :
    ComputableInPolyTime (fun x : ClosedPayloadFields => closedStagePayload (G.params x.1) x.2.1 x.2.2.1 x.2.2.2)
      encClosedPayloadFields (encOption encEvalLaneTracePayload) := by
  have hx := id' (encIn := encClosedPayloadFields)
  have hlam := hx.fst'
  have hplan := hx.snd'.fst'
  have hprior := hx.snd'.snd'.fst'
  have hgate := closedGateCode_polyTime.comp hx.snd'.snd'.snd'
  have htag := hgate.fst'
  have hwire := hgate.snd'.fst'
  have hfirst := hgate.snd'.snd'.fst'
  have hsecond := hgate.snd'.snd'.snd'
  have hinit := initialPayload_polyTime.comp (hplan.prod hwire)
  have hwords := (map (bitsAppend (fst encBits encBits) (snd encBits encBits))).comp hplan.snd'.snd'.snd'
  have hb1 := closedReplayOperand_polyTime.comp (hlam.prod (hplan.prod (hprior.prod hfirst)))
  have hb2 := closedReplayOperand_polyTime.comp (hlam.prod (hplan.prod (hprior.prod hsecond)))
  have hidentity := (sumInl encLaneWords (encProd encLaneWords encLaneWords)).comp hb1
  have hnand := (sumInr encLaneWords (encProd encLaneWords encLaneWords)).comp (hb1.prod hb2)
  have hmk := (optionSome encEvalLaneTracePayload).comp (sumInr encBits (encProd encLaneWords encEvalLaneOperands))
  have h := ite' (beq htag (const (0 : Fin 3))) hinit
    (ite' (beq htag (const (1 : Fin 3))) (hmk.comp (hwords.prod hnand)) (hmk.comp (hwords.prod hidentity)))
  refine h.of_enc_eq fun x => ?_
  rcases x with ⟨lam, plan, prior, gate⟩
  cases gate with
  | initial wire =>
    change encOption encEvalLaneTracePayload (closedStagePayload (G.params lam) plan prior (.initial wire)) =
      encOption encEvalLaneTracePayload
        ((plan.2.1[wire]?.getD (.inl plan.2.2.1)).elim (fun pair => some (.inl (pair.1 ++ pair.2))) (fun _ => none))
    unfold closedStagePayload
    dsimp only
    cases h : plan.2.1[wire]?.getD (.inl plan.2.2.1) <;> simp only [Sum.elim_inl, Sum.elim_inr]
  | identity wire operand => rfl
  | nand wire left right => rfl

end LevelledHE.Lib.GReadAlt

end
