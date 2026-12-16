module

public import LevelledHE.Lib.GClosed.Condition
public import LevelledHE.Lib.GClosed.GateLaws
public import LevelledHE.Lib.GClosed.Records

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib.Crypto Cslib.Circuits Cslib.Probability
open scoped NNReal

variable {F : ActionFamily} {p : Params} {D : GroupAction p.b} {C : P2.BooleanCircuit}

private theorem closedEventProbability_map {α β : Type} (law : PMF α) (f : α → β) (ok : β → Prop) :
    P2.closedEventProbability (law.map f) ok =
      P2.closedEventProbability law (fun x => ok (f x)) := by
  classical
  unfold P2.closedEventProbability
  rw [PMF.map_comp]
  rfl

private theorem closedSettingLaneLaw_probability (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    (prior : List (ClosedStage p.grid)) (u : Fin s.gates.length) (bit : Bool) :
    P2.closedEventProbability (closedSettingLaneLaw s schedule prior u)
      (fun lane => lane.read s.key.secret = bit) =
      Game.succProbability ((Procedure.runWithSchedule D (schedule p.b D.pointBits D.pp)
        (closedSettingGate s prior u)).map (fun (_, lane) => lane.read s.key.secret == bit)) := by
  unfold closedSettingLaneLaw Lib.GLevelled.freshProgramOutputs Procedure.runWithSchedule Program.runJoint
  simp only [P2.closedEventProbability, PMF.map_comp, Function.comp_def]
  congr 2
  funext output
  exact Bool.eq_iff_iff.mpr (by simp)

theorem closedSetting_bundle_laws (s : ClosedEvalSetting F p D C)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b)
    (schedule : EvalSchedule) (hError : (schedule p.b D.pointBits D.pp).HasError (D := D) (actionError p.b)) :
    s.BundleLaws schedule := by
  let fresh := fun i => (s.input i).isFresh
  let law := s.traceLaw schedule
  obtain ⟨V, count, hV, hcode, out, hout, hlast⟩ := closedVoteCircuit_exists C fresh
  let plan : Program P2.levelledVoteSignature C.1 s.gates.length := count ▸ V.program
  let value := plan.trace P2.levelledVoteInterpretation s.bits
  have hvalue : value (.gate out) = C.eval s.bits := closedVote_value_last hcode s.bits hlast
  have hcone : LaneVotes.outputCone plan out = Finset.univ := closedVote_outputCone hcode hlast
  refine ⟨closedGates_length_le C fresh, closedSetting_trace_finite s schedule,
    closedSetting_output_law s schedule, closedInput_good s, V, hV, count,
    ⟨out, hout, hlast, hvalue, hcone⟩, closedLaneCount_pos p, ?_⟩
  intro u run hoperands
  obtain ⟨stages, hstages, hrun, htuple⟩ := closedSetting_conditional_tuple s schedule u run
  have ⟨hlen, hwidth⟩ : stages.length = s.gates.length ∧ ∀ v : Fin s.gates.length,
      (stages[v.val]?.getD default).lanes.length = closedLaneCount p v := by
    obtain ⟨joint, hjoint, hjoint'⟩ := (PMF.mem_support_map_iff _ _ _).mp hstages
    change joint.2.2.1 = stages at hjoint'
    rw [← hjoint']
    exact closedSetting_stages_shape_on_support s schedule hjoint
  let conditional := LaneVotes.Trace.conditionBefore law u run
  let prior := stages.take u.val
  let laneLaw := closedSettingLaneLaw s schedule prior u
  let tagged : PMF (ClosedTaggedLane p.grid D.pointBits) := laneLaw.map Sum.inr
  let bundle := conditional.map fun state => (state.stages u).2
  have hb : bundle = PMF.pi (fun _ => tagged) := htuple
  refine ⟨?_, ?_⟩
  · change bundle = PMF.pi (fun i => bundle.map (· i))
    simp only [hb, PMF.pi_map_eval]
  · intro i
    have hm : conditional.map (fun state => (state.stages u).2 i) = tagged := by
      have h := congrArg (fun b : PMF (Fin (closedLaneCount p u) → ClosedTaggedLane p.grid D.pointBits) =>
        b.map (· i)) hb
      rw [PMF.pi_map_eval] at h
      exact (PMF.map_comp _ _ _).symm.trans h
    have hg : ∀ i,
        let wire := (plan.lines u).wires i
        LaneVotes.IsGood (7 / 10) s.correct (value wire)
          ((closedTraceOfStages (closedLaneCount p) stages).bundle s.inputBundle wire) := by
      rw [hrun]
      exact hoperands
    have hsuccess := closedSetting_gate_succeeds s hP hF plan hcode stages hlen hwidth u hg
    have hp := hsuccess.2.2 (schedule p.b D.pointBits D.pp) hError
    let ok := fun item => s.correct item (value (.gate u))
    change (73 / 100 : ℝ≥0) < P2.closedEventProbability conditional (fun state => ok ((state.stages u).2 i))
    rw [← closedEventProbability_map conditional (fun state => (state.stages u).2 i) ok, hm]
    change (73 / 100 : ℝ≥0) < P2.closedEventProbability (laneLaw.map Sum.inr) ok
    rw [closedEventProbability_map]
    change (73 / 100 : ℝ≥0) < P2.closedEventProbability laneLaw
      (fun lane => lane.read s.key.secret = value (.gate u))
    rw [closedSettingLaneLaw_probability]
    exact hp

theorem closedSetting_bundle_laws_of_procError (s : ClosedEvalSetting F p D C)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b)
    (schedule : EvalSchedule) (h : (closedSettingEval s).ScheduleHasError schedule) :
    s.BundleLaws schedule := by
  rcases closedSetting_scheduleError s schedule h with hzero | herr
  · have he : (EvalSchedule.exact p.b D.pointBits D.pp).HasError (D := D) (actionError p.b) := by
      change 0 ≤ actionError p.b
      unfold actionError
      positivity
    have hLaws := closedSetting_bundle_laws s hP hF EvalSchedule.exact he
    have hJoint := closedSetting_joint_eq_exact_of_zero s schedule hzero
    have htrace : s.traceLaw schedule = s.traceLaw EvalSchedule.exact := by
      rw [closedSetting_trace_law, closedSetting_trace_law, closedSettingStagesLaw,
        closedSettingStagesLaw, hJoint]
    have hproc : (closedSettingEval s).runController schedule = (closedSettingEval s).runController EvalSchedule.exact := by
      rw [closedSettingEval_runController, closedSettingEval_runController, hJoint]
    unfold ClosedEvalSetting.BundleLaws at hLaws ⊢
    dsimp only at hLaws ⊢
    change (_ ∧ (s.traceLaw schedule).support.Finite ∧
      (s.traceLaw schedule).map s.outputFromTrace = (closedSettingEval s).runController schedule ∧ _)
    rw [htrace, hproc]
    exact hLaws
  · exact closedSetting_bundle_laws s hP hF schedule herr

end LevelledHE.Lib.GClosed
end
