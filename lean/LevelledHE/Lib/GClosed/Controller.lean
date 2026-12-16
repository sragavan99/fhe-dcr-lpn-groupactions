module

public import LevelledHE.Lib.GClosed.Codec
public import LevelledHE.Lib.GClosed.Partition
public import LevelledHE.Lib.GClosed.Trace
public import LevelledHE.Lib.GClosed.Costs
public import LevelledHE.Lib.GLevelled.FiniteSupport

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GLevelled Lib.GRead Lib.GInfra Cslib.Probability Cslib.Quantum
open P2 (BooleanCircuit Density QWord)

variable {F : ActionFamily} {p : Params} {D : GroupAction p.b} {C : BooleanCircuit}

def closedSettingRawInput (s : ClosedEvalSetting F p D C) (i : ℕ) :
    ClosedCiphertext p.grid D.pointBits :=
  closedEvalInput p (s.key.rawEvalKey D.pointBits) ((List.ofFn s.ciphertexts)[i]?.getD [])

theorem closedSettingRawInput_at (s : ClosedEvalSetting F p D C) (i : Fin C.1) :
    closedSettingRawInput s i.val = s.input i := by
  simp only [closedSettingRawInput, ClosedEvalSetting.input,
    List.getElem?_eq_getElem (by simp : i.val < (List.ofFn s.ciphertexts).length),
    List.getElem_ofFn, Option.getD_some]

theorem closedSetting_gates_raw (s : ClosedEvalSetting F p D C) :
    closedGates C (fun i => (closedSettingRawInput s i.val).isFresh) = s.gates := by
  simp only [closedSettingRawInput_at, ClosedEvalSetting.gates]

noncomputable def closedSettingEval (s : ClosedEvalSetting F p D C) : EvalProcedure (List Bool) :=
  closedEval F p (closedKeyWords (some s.key)).evalKey (some C) (List.ofFn s.ciphertexts)

theorem closedSettingEval_eq (s : ClosedEvalSetting F p D C) :
    closedSettingEval s =
      EvalProcedure.ofRaw F p.b D.pointBits D.pp
        ⟨s.procedure.qubits, closedDelivered p <$> s.procedure.program⟩ :=
  closedEval_of_goodKey s.keyGood C (List.ofFn s.ciphertexts) List.length_ofFn

noncomputable def closedSettingJoint (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule) :
    PMF (List Bool × List Bool × List (ClosedStage p.grid) × Density (QWord s.procedure.qubits)) :=
  Program.runJoint D (schedule p.b D.pointBits D.pp) s.procedure.program s.procedure.initialState

noncomputable def closedSettingStagesLaw (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule) :
    PMF (List (ClosedStage p.grid)) :=
  (closedSettingJoint s schedule).map (fun (_, _, stages, _) => stages)

theorem closedSetting_trace_law (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule) :
    s.traceLaw schedule = (closedSettingStagesLaw s schedule).map (closedTraceOfStages (closedLaneCount p)) := by
  unfold ClosedEvalSetting.traceLaw Procedure.runWithSchedule closedSettingStagesLaw closedSettingJoint
  rw [PMF.map_comp, PMF.map_comp]
  rfl

theorem closedSetting_trace_finite (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule) :
    (s.traceLaw schedule).support.Finite := by
  have hf : (closedSettingJoint s schedule).support.Finite := by
    exact finite_runJointFrom_support _ _ _ _ _ _
  rw [closedSetting_trace_law, closedSettingStagesLaw, PMF.map_comp, PMF.support_map]
  exact hf.image _

theorem closedSettingEval_runController (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule) :
    (closedSettingEval s).runController schedule =
      (closedSettingJoint s schedule).map (fun (history, _, stages, _) => (history, closedDelivered p stages)) := by
  rw [closedSettingEval_eq]
  have hD : F.description p.b D.pp = some D := s.keyGood.2.1
  unfold EvalProcedure.runController EvalProcedure.run
  simp only [EvalProcedure.ofRaw, EvalProcedure.idealGate, hD, Option.bind_some, dite_true]
  change (Program.runJointFrom D.coherentGate (schedule p.b D.pointBits D.pp)
    (closedDelivered p <$> s.procedure.program) s.procedure.initialState [] []).map
      (fun (history, _, output, _) => (history, output)) = _
  rw [runJointFrom_map, PMF.map_comp]
  rfl

theorem closedSetting_scheduleError (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    (h : (closedSettingEval s).ScheduleHasError schedule) :
    (closedDelivered p <$> s.procedure.program).maxOperations true = 0 ∨
      (schedule p.b D.pointBits D.pp).HasError (D := D) (actionError p.b) := by
  rw [closedSettingEval_eq] at h
  have hD : F.description p.b D.pp = some D := s.keyGood.2.1
  simpa only [EvalProcedure.ScheduleHasError, EvalProcedure.ofRaw, hD, Option.bind_some, dite_true] using h

private theorem maxOperations_map {b width n : ℕ} {α β : Type} (f : α → β) (program : P2.Program b width n α) :
    (f <$> program).maxOperations true = program.maxOperations true := by
  change (program.bind fun a => .done (f a)).maxOperations true = _
  induction program with
  | done => rfl
  | gate _ _ next ih => simp only [P2.Program.bind, P2.Program.maxOperations, ih]
  | measure _ next ih => simp only [P2.Program.bind, P2.Program.maxOperations, ih]
  | primitive _ _ next ih => simp only [P2.Program.bind, P2.Program.maxOperations, ih]

theorem closedSetting_joint_eq_exact_of_zero (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    (h : (closedDelivered p <$> s.procedure.program).maxOperations true = 0) :
    closedSettingJoint s schedule = closedSettingJoint s EvalSchedule.exact := by
  rw [maxOperations_map] at h
  exact runJointFrom_eq_of_zero_primitives D _ _ h _ _ _

theorem closedSetting_stages_shape_on_support (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    {result : List Bool × List Bool × List (ClosedStage p.grid) × Density (QWord s.procedure.qubits)}
    (hs : result ∈ (closedSettingJoint s schedule).support) :
    result.2.2.1.length = s.gates.length ∧
      ∀ u : Fin s.gates.length, (result.2.2.1[u.val]?.getD default).lanes.length = closedLaneCount p u := by
  have shape := closedStages_shape p D.order D.pointBits C (s.key.rawEvalKey D.pointBits) (List.ofFn s.ciphertexts)
  change s.procedure.program.AllLeaves (fun stages =>
    stages.length = (closedGates C (fun i => (closedSettingRawInput s i.val).isFresh)).length ∧
      ∀ u : Fin (closedGates C (fun i => (closedSettingRawInput s i.val).isFresh)).length,
        (stages[u.val]?.getD default).lanes.length = closedLaneCount p u) at shape
  rw [closedSetting_gates_raw s] at shape
  exact allLeaves_of_mem_runJointFrom _ _ shape hs

end LevelledHE.Lib.GClosed
end
