module

public import CslibFrontier.Probability.PMF.Map
public import LevelledHE.Lib.GClosed.Operands
public import LevelledHE.Lib.GClosed.Delivery
public import LevelledHE.Lib.GClosed.LaneCodec

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GLevelled Lib.GInfra Cslib.Probability Cslib.Quantum
open P2 (BooleanCircuit Density QWord)

variable {F : ActionFamily} {p : Params} {D : GroupAction p.b} {C : BooleanCircuit}

private theorem closedStageFold_records (p : Params) (order width : ℕ)
    (key : ClosedEvalKey p.dictionaryList.length width) (input : ℕ → ClosedCiphertext p.grid width)
    (gates : List ClosedGate) (indices : List (Fin gates.length))
    (ideal : Gate (p.b + width + width)) (schedule : FixedSchedule p.b width)
    (prior : List (ClosedStage p.grid))
    (ρ : Density (QWord (gates.length * closedLaneCapacity p gates.length * closedSlotWidth p width gates.length)))
    (record : List Bool)
    (result : List Bool × List Bool × List (ClosedStage p.grid) ×
      Density (QWord (gates.length * closedLaneCapacity p gates.length * closedSlotWidth p width gates.length)))
    (hr : result ∈ (Program.runJointFrom ideal schedule
      (indices.foldlM (closedStageStep p order width key input gates) prior)
      ρ (prior.flatMap ClosedStage.record) record).support) :
    result.1 = result.2.2.1.flatMap ClosedStage.record := by
  induction indices generalizing prior ρ record result with
  | nil =>
    rw [List.foldlM_nil] at hr
    have he : result = (prior.flatMap ClosedStage.record, record, prior, ρ) :=
      (PMF.mem_support_pure_iff _ _).mp hr
    rw [he]
  | cons u indices ih =>
    rw [List.foldlM_cons] at hr
    change result ∈ (Program.runJointFrom ideal schedule
      ((closedStageStep p order width key input gates prior u).bind
        (indices.foldlM (closedStageStep p order width key input gates)))
      ρ (prior.flatMap ClosedStage.record) record).support at hr
    rw [runJointFrom_bind] at hr
    obtain ⟨⟨history, rec, acc, post⟩, ha, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    let bundle := closedBundleProgram p order width key input gates prior u
    have hstep : closedStageStep p order width key input gates prior u =
        (fun out : List Bool × List (Lane p.grid) => prior ++ [ClosedStage.mk out.1 out.2]) <$>
          bundle.recordOutcomes := rfl
    have hOnly : Program.OnlyAction bundle := (closedBundleProgram_actionCount p order width key input gates prior u).1
    rw [hstep, runJointFrom_map, runJointFrom_recordOutcomes _ _ _ hOnly, PMF.map_comp] at ha
    obtain ⟨⟨localHistory, localRecord, lanes, ρ'⟩, _, hh⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    have hHistory : history = acc.flatMap ClosedStage.record := by
      have hf := congrArg Prod.fst hh
      have hAcc := congrArg (fun out => out.2.2.1) hh
      change prior.flatMap ClosedStage.record ++ localHistory = history at hf
      change prior ++ [ClosedStage.mk localHistory lanes] = acc at hAcc
      rw [← hf, ← hAcc, List.flatMap_append, List.flatMap_singleton]
    change result ∈ (Program.runJointFrom ideal schedule
      (indices.foldlM (closedStageStep p order width key input gates) acc) post history rec).support at hb
    rw [hHistory] at hb
    exact ih _ _ _ _ hb

theorem closedSetting_records (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    {r : List Bool × List Bool × List (ClosedStage p.grid) × Density (QWord s.procedure.qubits)}
    (hr : r ∈ (closedSettingJoint s schedule).support) :
    r.1 = r.2.2.1.flatMap ClosedStage.record := by
  let input := closedSettingRawInput s
  let gates := closedGates C fun i => (input i.val).isFresh
  change r ∈ (Program.runJointFrom D.coherentGate (schedule p.b D.pointBits D.pp)
    (closedStages p D.order D.pointBits C (s.key.rawEvalKey D.pointBits) (List.ofFn s.ciphertexts)).program
    s.procedure.initialState [] []).support at hr
  rw [closedStages_as_fold] at hr
  exact closedStageFold_records p D.order D.pointBits (s.key.rawEvalKey D.pointBits) input gates
    (List.finRange gates.length) D.coherentGate (schedule p.b D.pointBits D.pp) []
    s.procedure.initialState [] r hr

theorem closedSetting_output_law (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule) :
    (s.traceLaw schedule).map s.outputFromTrace = (closedSettingEval s).runController schedule := by
  rw [closedSetting_trace_law, closedSettingStagesLaw, closedSettingEval_runController,
    PMF.map_comp, PMF.map_comp]
  apply Cslib.Probability.PMF.map_congr_on_support
  intro result hr
  obtain ⟨hLen, hWidth⟩ := closedSetting_stages_shape_on_support s schedule hr
  have hRec := closedSetting_records s schedule hr
  change s.outputFromTrace (closedTraceOfStages (closedLaneCount p) result.2.2.1) =
    (result.1, closedDelivered p result.2.2.1)
  rw [closedSetting_outputFromTrace s _ hLen hWidth, hRec]

theorem closedSetting_output_good (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    (run : s.Trace) (hrun : run ∈ (s.traceLaw schedule).support) (out : Fin s.gates.length)
    (hlast : out.val + 1 = s.gates.length)
    (hg : LaneVotes.IsGood (7 / 10) s.correct (C.eval s.bits) (run.bundle s.inputBundle (.gate out))) :
    s.key.GoodCiphertext D (s.outputFromTrace run).2 (C.eval s.bits) := by
  rw [closedSetting_trace_law, closedSettingStagesLaw, PMF.map_comp] at hrun
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hrun
  let stages := r.2.2.1
  let stage := stages[out.val]?.getD default
  obtain ⟨hLen, hWidth⟩ := closedSetting_stages_shape_on_support s schedule hr
  change s.key.GoodCiphertext D
    (s.outputFromTrace (closedTraceOfStages (closedLaneCount p) stages)).2 (C.eval s.bits)
  rw [closedSetting_outputFromTrace s stages hLen hWidth, closedDelivered_eq_at p stages hLen out hlast]
  have hCount : stage.lanes.length = closedLaneCount p out := hWidth out
  have hCount' : stage.lanes.length = p.nu := by simpa only [closedLaneCount, ite_eq_left hlast] using hCount
  change LaneVotes.IsGood (7 / 10) s.correct (C.eval s.bits)
    (List.ofFn (closedTagStage (width := D.pointBits) (n := closedLaneCount p out) stage).2) at hg
  rw [closedTagStage_lanes stage hCount, closedSetting_good_tagged_bundle] at hg
  exact ⟨stage.lanes, hCount' ▸ decodeBundle_bundleWord stage.lanes, hg⟩

end LevelledHE.Lib.GClosed
end
