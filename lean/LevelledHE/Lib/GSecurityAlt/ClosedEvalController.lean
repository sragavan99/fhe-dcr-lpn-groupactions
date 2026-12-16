module

public import LevelledHE.Lib.GClosed.EvalPlanOutput
public import LevelledHE.Lib.GClosed.EvalReplay
public import LevelledHE.Lib.GSecurityAlt.ControlTrace
import LevelledHE.Lib.GSetupAlt.PhaseCommandMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

namespace LevelledHE.Lib.GSecurityAlt

open G Cslib Turing.MultiTapeTM ComputableInPolyTime
open Lib.GClosed Lib.GCycleAlt Lib.GSetupAlt

private abbrev ClosedGateFields := ℕ × ℕ × ℕ × ℕ
private abbrev encClosedGateFields : ClosedGateFields ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd encNat encNat))

private def readClosedGateFields : Decoder encClosedGateFields :=
  Decoder.unary.pair (Decoder.nat.pair (Decoder.nat.pair Decoder.nat))

private def closedGateOfFields (x : ClosedGateFields) : ClosedGate :=
  if x.1 = 0 then .initial x.2.1
  else if x.1 = 1 then .nand x.2.1 x.2.2.1 x.2.2.2
  else .identity x.2.1 x.2.2.1

private theorem closedGateOfFields_polyTime :
    ComputableInPolyTime closedGateOfFields encClosedGateFields encClosedGate := by
  have hx := id' (encIn := encClosedGateFields)
  have htag := hx.fst'
  have hw := hx.snd'.fst'
  have hl := hx.snd'.snd'.fst'
  have hr := hx.snd'.snd'.snd'
  have hinit : ComputableInPolyTime (fun x : ClosedGateFields => ClosedGate.initial x.2.1)
      encClosedGateFields encClosedGate :=
    ((const (0 : Fin 3) (encOut := encFinEnum (Fin 3))).prod
      (hw.prod (const (0, 0) (encOut := encProd encNat encNat)))).of_enc_eq fun _ => rfl
  have hnand : ComputableInPolyTime (fun x : ClosedGateFields => ClosedGate.nand x.2.1 x.2.2.1 x.2.2.2)
      encClosedGateFields encClosedGate :=
    ((const (1 : Fin 3) (encOut := encFinEnum (Fin 3))).prod (hw.prod (hl.prod hr))).of_enc_eq fun _ => rfl
  have hid : ComputableInPolyTime (fun x : ClosedGateFields => ClosedGate.identity x.2.1 x.2.2.1)
      encClosedGateFields encClosedGate :=
    ((const (2 : Fin 3) (encOut := encFinEnum (Fin 3))).prod
      (hw.prod (hl.prod (const 0 (encOut := encNat))))).of_enc_eq fun _ => rfl
  exact (ite' (beq htag (const 0)) hinit (ite' (beq htag (const 1)) hnand hid)).of_enc_eq fun x => by
    simp only [closedGateOfFields, beq_iff_eq]

private def eraseGateTag (x : ClosedGateCode) : ClosedGateFields := (x.1.val, x.2)

private theorem encClosedGate_fields (gate : ClosedGate) :
    encClosedGate gate = encClosedGateFields (eraseGateTag (closedGateCode gate)) := by
  change encClosedGateCode (closedGateCode gate) = _
  simp only [encClosedGateCode, encClosedGateFields, eraseGateTag, Cslib.Encoding.encProd_apply,
    encFinEnum_fin_apply]

private def closedGateDecoder : PartialDecoder encClosedGate :=
  PartialDecoder.checked (fun word => some (closedGateOfFields (readClosedGateFields.decode word)))
    (fun gate => by
      rw [encClosedGate_fields, Decoder.decode_enc]
      cases gate <;> rfl)
    ((optionSome encClosedGate).comp (closedGateOfFields_polyTime.comp readClosedGateFields.computableInPolyTime))

private def closedEvalWordsDecoder : PartialDecoder encClosedEvalWords :=
  .ofDecoder ((Decoder.bits.pair Decoder.bits).pair (Decoder.bits.pair Decoder.bits).list)

private def closedOperandCodeDecoder : PartialDecoder encClosedOperandCode :=
  .ofDecoder ((Decoder.bits.pair Decoder.bits).sum Decoder.bits)

private def closedEvalPlanDecoder : PartialDecoder encClosedEvalPlan :=
  closedGateDecoder.list.pair (closedOperandCodeDecoder.list.pair closedEvalWordsDecoder)

private def closedEvalMachinePlanDecoder : PartialDecoder encClosedEvalMachinePlan :=
  (PartialDecoder.ofDecoder Decoder.unary).pair ((PartialDecoder.ofDecoder Decoder.unary).pair
    ((PartialDecoder.ofDecoder Decoder.nat).pair closedEvalPlanDecoder))

/-- Decode only complete, canonical words in the builder's plan encoding. -/
@[no_expose] def closedControlPlanDecoder : PartialDecoder encClosedControlPlan :=
  (PartialDecoder.ofDecoder Decoder.bits).sum closedEvalMachinePlanDecoder

/-- Replay the fallback or the ordered cone of a closed Eval plan. -/
def closedControlTrace (render : ClosedLaneRenderer) : ClosedControlPlan → CommandTrace (List Bool)
  | .inl fallback => CommandTrace.pure fallback
  | .inr plan => renderClosedStages render plan

/-- A closed evaluator query uses a binary step and the supplied observation prefix. -/
def closedControlCommand (render : ClosedLaneRenderer) (plan : ClosedControlPlan) (step : ℕ)
    (history : List Bool) : Option (List Bool) :=
  let out := closedControlTrace render plan history
  ProgramTrace.traceCommand out.1 out.2.1 step history.length

/-- The native evaluator controller decodes its full plan field before replaying any command. -/
def closedControllerOn (render : ClosedLaneRenderer) (x : P2.QuantumControllerInput) : Option (List Bool) :=
  (closedControlPlanDecoder.decode x.1).elim none fun plan => closedControlCommand render plan x.2.1 x.2.2

theorem closedControllerOn_encode (render : ClosedLaneRenderer) (plan : ClosedControlPlan) (step : ℕ)
    (history : List Bool) :
    closedControllerOn render (encClosedControlPlan plan, step, history) =
      closedControlCommand render plan step history := by
  simp only [closedControllerOn, PartialDecoder.decode_enc, Option.elim_some]

/-- Trace agreement implies agreement of every indexed query on an ordinary plan. -/
theorem closedControlCommand_of_branch_eq {b width n : ℕ} (render : ClosedLaneRenderer)
    (plan : ClosedEvalMachinePlan) (program : P2.Program b width n (List Bool))
    (agree : renderClosedStages render plan = ProgramTrace.branch Fin.val program)
    (step : ℕ) (history : List Bool) :
    closedControlCommand render (.inr plan) step history = program.command id step history := by
  change (let out := renderClosedStages render plan history
    ProgramTrace.traceCommand out.1 out.2.1 step history.length) = _
  rw [agree]
  exact ProgramTrace.traceCommand_eq program id step history

theorem closedControlCommand_fallback (render : ClosedLaneRenderer) (word : List Bool)
    (step : ℕ) (history : List Bool) :
    closedControlCommand render (.inl word) step history =
      (P2.Program.done (κ := 0) (p := 0) (n := 0) word).command id step history :=
  ProgramTrace.traceCommand_eq (P2.Program.done (κ := 0) (p := 0) (n := 0) word) id step history

private theorem closedControlTrace_polyTime (render : ClosedLaneRenderer)
    (h : TracePolyTime (renderClosedStages render) encClosedEvalMachinePlan encBits) :
    TracePolyTime (closedControlTrace render) encClosedControlPlan encBits := by
  let encQuery := encProd encClosedControlPlan encBits
  have hin := fst encClosedControlPlan encBits
  have hh := snd encClosedControlPlan encBits
  have hbase : TracePolyTime (fun word : List Bool => CommandTrace.pure word) encBits encBits :=
    TracePolyTime.pure id'
  have hm := sumElimWithInput
    (left := fun (x : ClosedControlPlan × List Bool) fallback => CommandTrace.pure fallback x.2)
    (right := fun (x : ClosedControlPlan × List Bool) plan => renderClosedStages render plan x.2) hin
    (ComputableInPolyTime.comp hbase ((snd encQuery encBits).prod (hh.comp (fst encQuery encBits))))
    (ComputableInPolyTime.comp h ((snd encQuery encClosedEvalMachinePlan).prod
      (hh.comp (fst encQuery encClosedEvalMachinePlan))))
  refine hm.of_enc_eq ?_
  rintro ⟨fallback | plan, history⟩ <;> rfl

private theorem closedControlCommand_polyTime (render : ClosedLaneRenderer)
    (h : TracePolyTime (renderClosedStages render) encClosedEvalMachinePlan encBits) :
    ComputableInPolyTime (fun x : ClosedControlPlan × ℕ × List Bool =>
      closedControlCommand render x.1 x.2.1 x.2.2)
      (encProd encClosedControlPlan (encProd encNat encBits)) (encSilentOption encBits) := by
  have hp := fst encClosedControlPlan (encProd encNat encBits)
  have hx := snd encClosedControlPlan (encProd encNat encBits)
  have ht := ComputableInPolyTime.comp (closedControlTrace_polyTime render h) (hp.prod hx.snd')
  exact traceCommand_polyTime.comp (ht.fst'.prod (ht.snd'.fst'.prod (hx.fst'.prod (length_bits.comp hx.snd'))))

/-- The controller's polynomial-time certificate follows from polynomial stage replay. -/
theorem closedControllerOn_polyTime (render : ClosedLaneRenderer)
    (h : TracePolyTime (renderClosedStages render) encClosedEvalMachinePlan encBits) :
    ComputableInPolyTime (closedControllerOn render) P2.encQuantumControllerInput
      (Cslib.Encoding.encOption encBits) := by
  let rest := encProd encNat encBits
  let input := encProd encBits rest
  let middle := encProd input encClosedControlPlan
  let run (x : P2.QuantumControllerInput) (plan : ClosedControlPlan) := closedControlCommand render plan x.2.1 x.2.2
  have hdecode := closedControlPlanDecoder.computable.comp (fst encBits rest)
  have hquery : ComputableInPolyTime
      (fun x : P2.QuantumControllerInput × ClosedControlPlan => (x.2, x.1.2))
      middle (encProd encClosedControlPlan rest) :=
    (snd input encClosedControlPlan).prod (fst input encClosedControlPlan).snd'
  exact (explicitOption_polyTime encBits).comp
    (hdecode.optionElimWithInput (body := run) (const none) ((closedControlCommand_polyTime render h).comp hquery))

/-- On supported keys, the strict plan emitted by the builder reproduces the frozen
controller command whenever the ordinary branches have the same complete trace. -/
theorem closedControllerOn_build_eq (render : ClosedLaneRenderer)
    (hReplay : ∀ (lam order width : ℕ) (C : P2.BooleanCircuit)
      (key : ClosedEvalKey (G.params lam).dictionaryList.length width) (cts : List (List Bool)),
      C.1 = cts.length →
      renderClosedStages render (lam, width, order,
        assembleClosedEvalPlan (width, levelledOutputWidth (G.params lam), closedEvalKeyWords key, C, cts)) =
        ProgramTrace.branch Fin.val (closedDelivered (G.params lam) <$>
          (closedStages (G.params lam) order width C key cts).program))
    (F : ActionFamily) {x : QuantumEvalInput}
    (hx : (closedScheme F).SupportedKey x.lam () P2.QuantumKeys.evalKey x.evalKey)
    (step : ℕ) (history : List Bool) :
    closedControllerOn render (encClosedControlPlan (buildClosedEval F x).2, step, history) =
      ((closedScheme F).evaluateOn x).procedure.program.command id step history := by
  let p := G.params x.lam
  let command (proc : EvalProcedure (List Bool)) := proc.procedure.program.command id step history
  change _ = command (closedEval F p x.evalKey (P2.BooleanCircuit.decode x.circuit) x.ciphertexts)
  rw [closedControllerOn_encode, buildClosedEval_description]
  have hplan := congrArg Prod.fst (prepareClosedEval_agrees F hx)
  change prepareClosedEval F x = _ at hplan
  rw [hplan]
  unfold closedEval
  dsimp only
  rcases hKey : readClosedKey F (G.params x.lam).b x.evalKey with _ | ⟨pp, desc, fields⟩
  · exact closedControlCommand_fallback render _ _ _
  cases P2.BooleanCircuit.decode x.circuit with
  | none => exact closedControlCommand_fallback render _ _ _
  | some C =>
    dsimp only
    by_cases hArity : C.1 = x.ciphertexts.length
    · obtain ⟨hDesc, hWidth, _⟩ := supportedEvalKey_parsed F hx hKey
      have hFormat : pp.length = F.descriptionBits p.b ∧ desc.pointBits = F.pointBits p.b ∧
          C.1 = x.ciphertexts.length := ⟨hDesc, hWidth, hArity⟩
      rw [ite_eq_left hArity, ite_eq_left hFormat]
      cases decodeClosedEvalFields (G.params x.lam).dictionaryList.length desc.pointBits fields with
      | none => exact closedControlCommand_fallback render _ _ _
      | some key =>
        exact closedControlCommand_of_branch_eq render _ _ (hReplay x.lam desc.order desc.pointBits C
          key x.ciphertexts hArity) _ _
    · have hFormat : ¬ (pp.length = F.descriptionBits p.b ∧ desc.pointBits = F.pointBits p.b ∧
          C.1 = x.ciphertexts.length) := fun hg => hArity hg.2.2
      rw [ite_eq_right hArity, ite_eq_right hFormat]
      exact closedControlCommand_fallback render _ _ _

end LevelledHE.Lib.GSecurityAlt

end
