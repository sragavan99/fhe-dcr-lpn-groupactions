module

public import LevelledHE.Lib.GClosed.EvalBuilder
public import LevelledHE.Lib.GClosed.OperationBudget
public import LevelledHE.Lib.GLevelled.MachineBudget
public import LevelledHE.Lib.GCycleAlt.ClosedSlotMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

@[expose] public section

namespace LevelledHE.Lib.GClosed

set_option maxRecDepth 4096

open G Cslib Lib.GCycleAlt Lib.GSetupAlt
open Turing.MultiTapeTM ComputableInPolyTime
open P2 (BooleanCircuit)

abbrev ClosedControlPlan := List Bool ⊕ ClosedEvalMachinePlan

abbrev encClosedControlPlan : ClosedControlPlan ↪ List Bool :=
  encSum encBits encClosedEvalMachinePlan

private abbrev StageQubitInput := ℕ × ℕ × ℕ
private abbrev encStageQubitInput : StageQubitInput ↪ List Bool :=
  encProd encUnary (encProd encUnary encUnary)

private def countStageQubits (p : Params) (width n : ℕ) : ℕ :=
  n * closedLaneCapacity p n * closedSlotWidth p width n

private def stageQubitsWith (paramsAt : ℕ → Params) (x : StageQubitInput) : ℕ :=
  countStageQubits (paramsAt x.1) x.2.1 x.2.2

private abbrev stageQubitCount := stageQubitsWith G.params

private def planQubitFields (plan : ClosedEvalMachinePlan) : StageQubitInput :=
  (plan.1, plan.2.1, plan.2.2.2.1.length)

private def planFieldMap (f : StageQubitInput → ℕ) (plan : ClosedEvalMachinePlan) : ℕ :=
  f (planQubitFields plan)

private abbrev planQubits := planFieldMap stageQubitCount

private theorem planQubitFields_polyTime :
    ComputableInPolyTime planQubitFields encClosedEvalMachinePlan encStageQubitInput := by
  have hp := id' (encIn := encClosedEvalMachinePlan)
  exact hp.fst'.prod (hp.snd'.fst'.prod (length_list' hp.snd'.snd'.snd'.fst'))

private theorem stageQubitCount_polyTime :
    ComputableInPolyTime stageQubitCount encStageQubitInput encUnary :=
  closedStageQubits_unary

private theorem planQubits_polyTime :
    ComputableInPolyTime planQubits encClosedEvalMachinePlan encUnary :=
  stageQubitCount_polyTime.comp planQubitFields_polyTime

private theorem prependTrue_polyTime {f : ℕ → List Bool}
    (hf : ComputableInPolyTime f encUnary encBits) :
    ComputableInPolyTime (fun n => true :: f n) encUnary encBits :=
  (bitsAppend (const [true]) hf).of_enc_eq fun _ => rfl

private def fallbackAtWidth (n : ℕ) : List Bool := true :: List.replicate n false

private theorem fallbackAtWidth_polyTime : ComputableInPolyTime fallbackAtWidth encUnary encBits :=
  prependTrue_polyTime (bitsReplicate false)

private theorem fallbackAtWidth_eq (p : Params) :
    fallbackAtWidth (levelledOutputWidth p) = closedEvalFallback p := rfl

private def fallbackControlPlan (lam : ℕ) : ℕ × ClosedControlPlan :=
  (0, .inl (fallbackAtWidth (levelledOutputWidth (G.params lam))))

private theorem fallbackControlPlan_polyTime :
    ComputableInPolyTime fallbackControlPlan encUnary (encProd encUnary encClosedControlPlan) :=
  (const 0).prod ((sumInl encBits encClosedEvalMachinePlan).comp
    (fallbackAtWidth_polyTime.comp levelledOutputWidth_unary))

private abbrev encPlanFinalInput := encProd encUnary encClosedEvalPlanResult
private abbrev encPlanFinalOutput := encProd encUnary encClosedControlPlan

private def finishControlPlan (x : ℕ × Option ClosedEvalMachinePlan) : ℕ × ClosedControlPlan :=
  x.2.elim (fallbackControlPlan x.1) (fun plan => (planQubits plan, .inr plan))

private theorem finishControlPlan_polyTime :
    ComputableInPolyTime finishControlPlan encPlanFinalInput encPlanFinalOutput :=
  optionElimWithInput (body := fun (_ : ℕ × Option ClosedEvalMachinePlan) (plan : ClosedEvalMachinePlan) =>
      (planQubits plan, (Sum.inr plan : ClosedControlPlan)))
    (snd encUnary encClosedEvalPlanResult)
    (fallbackControlPlan_polyTime.comp (fst encUnary encClosedEvalPlanResult))
    ((planQubits_polyTime.prod (sumInr encBits encClosedEvalMachinePlan)).comp
      (snd encPlanFinalInput encClosedEvalMachinePlan))

/-- The two builder outputs are the allocated fresh-register count and the typed
controller plan. A fallback plan contains the exact output word. -/
@[no_expose] def buildClosedEval (F : ActionFamily) (x : QuantumEvalInput) : ℕ × ClosedControlPlan :=
  finishControlPlan (x.lam, prepareClosedEval F x)

theorem buildClosedEval_description (F : ActionFamily) (x : QuantumEvalInput) :
    (buildClosedEval F x).2 =
      (prepareClosedEval F x).elim (.inl (closedEvalFallback (G.params x.lam))) Sum.inr := by
  unfold buildClosedEval finishControlPlan
  cases prepareClosedEval F x with
  | none => exact congrArg Sum.inl (fallbackAtWidth_eq (G.params x.lam))
  | some plan => rfl

private theorem planFieldMap_tuple (f : StageQubitInput → ℕ) (lam width order : ℕ)
    (plan : ClosedEvalPlan) :
    planFieldMap f (lam, width, order, plan) = f (lam, width, plan.1.length) := rfl

private theorem stageQubitCount_tuple (lam width n : ℕ) :
    stageQubitCount (lam, width, n) = countStageQubits (G.params lam) width n := rfl

private theorem closedStages_qubits_eq_count (p : Params) (order width : ℕ)
    (C : BooleanCircuit) (key : ClosedEvalKey p.dictionaryList.length width) (cts : List (List Bool)) :
    (closedStages p order width C key cts).qubits =
      countStageQubits p width (closedGates C (fun i => (closedEvalInput p key (cts[i.val]?.getD [])).isFresh)).length :=
  rfl

private theorem assembleGateCount (p : Params) (width : ℕ) (C : BooleanCircuit)
    (key : ClosedEvalKey p.dictionaryList.length width) (cts : List (List Bool))
    (hArity : C.1 = cts.length) :
    (assembleClosedEvalPlan (width, levelledOutputWidth p, closedEvalKeyWords key, C, cts)).1.length =
      (closedGates C (fun i => (closedEvalInput p key (cts[i.val]?.getD [])).isFresh)).length :=
  congrArg List.length (assembleClosedEvalPlan_gates p key C cts hArity)

private theorem planQubits_agrees (p : Params) (lam order width : ℕ) (hp : G.params lam = p)
    (C : BooleanCircuit) (key : ClosedEvalKey p.dictionaryList.length width) (cts : List (List Bool))
    (hArity : C.1 = cts.length) :
    planQubits (lam, width, order,
      assembleClosedEvalPlan (width, levelledOutputWidth p, closedEvalKeyWords key, C, cts)) =
        (closedStages p order width C key cts).qubits := by
  let gates := closedGates C (fun i => (closedEvalInput p key (cts[i.val]?.getD [])).isFresh)
  let plan := assembleClosedEvalPlan (width, levelledOutputWidth p, closedEvalKeyWords key, C, cts)
  calc
    planQubits (lam, width, order, plan) = stageQubitCount (lam, width, plan.1.length) :=
      planFieldMap_tuple stageQubitCount lam width order plan
    _ = countStageQubits (G.params lam) width plan.1.length :=
      stageQubitCount_tuple lam width plan.1.length
    _ = countStageQubits p width plan.1.length :=
      congrArg (fun params => countStageQubits params width plan.1.length) hp
    _ = countStageQubits p width gates.length :=
      congrArg (countStageQubits p width) (assembleGateCount p width C key cts hArity)
    _ = (closedStages p order width C key cts).qubits :=
      (closedStages_qubits_eq_count p order width C key cts).symm

theorem buildClosedEval_qubits (F : ActionFamily) {x : QuantumEvalInput}
    (hx : (closedScheme F).SupportedKey x.lam () P2.QuantumKeys.evalKey x.evalKey) :
    (buildClosedEval F x).1 = ((closedScheme F).evaluateOn x).procedure.qubits := by
  change (finishControlPlan (x.lam, prepareClosedEval F x)).1 = _
  let good (y : Option ClosedEvalMachinePlan × ℕ) : Prop :=
    (finishControlPlan (x.lam, y.1)).1 = y.2
  change good (prepareClosedEval F x, ((closedScheme F).evaluateOn x).procedure.qubits)
  rw [prepareClosedEval_agrees F hx]
  dsimp only
  rcases readClosedKey F (G.params x.lam).b x.evalKey with _ | ⟨pp, desc, fields⟩
  · rfl
  cases BooleanCircuit.decode x.circuit with
  | none => rfl
  | some C =>
    dsimp only
    by_cases hArity : C.1 = x.ciphertexts.length
    · erw [ite_eq_left hArity]
      cases decodeClosedEvalFields (G.params x.lam).dictionaryList.length desc.pointBits fields with
      | none => rfl
      | some key => exact planQubits_agrees _ _ _ _ rfl C key _ hArity
    · erw [ite_eq_right hArity]
      rfl

/-- The raw builder's polynomial clock is measured on the whole encoding and is charged on
every supported evaluation key. The machine also computes its specified output on other keys. -/
theorem buildClosedEval_clock (F : ActionFamily) :
    ∃ (T S : QuantumEvalInput → ℕ) (P : Polynomial ℕ),
      ComputableInTimeAndSpace (fun x => ((buildClosedEval F x).1,
        encClosedControlPlan (buildClosedEval F x).2)) encQuantumEvalInput (encProd encUnary encBits) T S ∧
      ∀ x, (closedScheme F).SupportedKey x.lam () P2.QuantumKeys.evalKey x.evalKey →
        T x ≤ P.eval (encQuantumEvalInput x).length := by
  let fields := encProd encUnary (encProd encBits (encProd encBits (encList encBits)))
  have hFields : ComputableInPolyTime (fun x : QuantumEvalInput =>
      (x.lam, x.evalKey, x.circuit, x.ciphertexts)) encQuantumEvalInput fields := .of_eq fun _ => rfl
  obtain ⟨tL, sL, htL, _, hLam⟩ := hFields.fst'.exists_computableInO
  obtain ⟨tP, sP, P, hPrepare, hPrepareT⟩ := prepareClosedEval_clock F
  obtain ⟨tF, sF, htF, _, hFinish⟩ := finishControlPlan_polyTime.exists_computableInO
  have hPair := hLam.prod hPrepare
  have hBuild := (hFinish.comp hPair).of_enc_eq
    (g := fun x => ((buildClosedEval F x).1, encClosedControlPlan (buildClosedEval F x).2))
    (encC := encProd encUnary encBits) fun _ => rfl
  let X := {x : QuantumEvalInput // (closedScheme F).SupportedKey x.lam () P2.QuantumKeys.evalKey x.evalKey}
  let size (a : X) := (encQuantumEvalInput a.1).length
  have hp : PolyBounded size (fun a => tP a.1) :=
    (PolyBounded.of_polynomiallyBounded size (PolynomiallyBounded.polynomial_eval P)).mono
      fun a => hPrepareT a.1 a.2
  have hPairT := (htL.comp (g := fun a : X => a.1) PolyBounded.self).add hp
  have hPairL := inO_output_polyBounded hPair hPairT
  obtain ⟨k, hMachine, _⟩ := hBuild
  obtain ⟨bound, hbound, hTime⟩ := (PolyBounded.const k).mul
    ((hPairT.add (htF.comp hPairL)).add (PolyBounded.const 1))
  obtain ⟨Q, hQ⟩ := hbound.exists_polynomial_le
  exact ⟨_, _, Q, hMachine, fun x hx => (hTime (⟨x, hx⟩ : X)).trans (hQ _).2⟩

/-- Assemble the work certificate from the raw builder and an indexed replay machine.
The classical builder is charged on the same supported-key domain as the evaluator. -/
theorem closedEvalEfficient_of_controller (F : ActionFamily)
    (command : P2.QuantumControllerInput → Option (List Bool))
    (hTime : ComputableInPolyTime command P2.encQuantumControllerInput (Cslib.Encoding.encOption encBits))
    (hCommand : ∀ x, (closedScheme F).SupportedKey x.lam () P2.QuantumKeys.evalKey x.evalKey →
      ∀ step history,
        command (encClosedControlPlan (buildClosedEval F x).2, step, history) =
          ((closedScheme F).evaluateOn x).procedure.program.command id step history) :
    (closedScheme F).EvalEfficient := by
  obtain ⟨T, S, B, hBuilder, hClock⟩ := buildClosedEval_clock F
  obtain ⟨O, hOps⟩ := closedEval_operations_polynomial F
  exact Lib.GLevelled.evalEfficient_of_machines (closedScheme F)
    (fun x => (buildClosedEval F x).1) (fun x => encClosedControlPlan (buildClosedEval F x).2)
    command hBuilder ⟨B, fun ⟨⟩ x hKey => hClock x hKey⟩ hTime
    ⟨O, fun _ x _ => hOps x⟩ (fun ⟨⟩ _ hx => buildClosedEval_qubits F hx)
    (fun ⟨⟩ x hx step history _ _ => hCommand x hx step history)

end LevelledHE.Lib.GClosed
end
