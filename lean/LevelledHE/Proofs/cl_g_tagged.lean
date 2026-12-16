module

public import LevelledHE.Statements.cl_g_tagged
public import LevelledHE.Lib.GLevelled.FiniteSupport
public import LevelledHE.Lib.GLevelled.VoteCircuit
public import LevelledHE.Lib.GLevelled.WordLength
public import LevelledHE.Lib.GLevelled.VoteBounds
public import LevelledHE.Lib.GLevelled.Record
public import LevelledHE.Lib.GLevelled.Execution
public import LevelledHE.Lib.GInfraAlt.LevelledKeyCodec

@[expose] public section

namespace LevelledHE

open Cslib.Probability G
open P2 (BooleanCircuit)

namespace Lib.GLevelled

variable {p : Params} {L : ℕ} {C : BooleanCircuit} {D : GroupAction p.b}

theorem given_bundle_good (s : LevelledLaneSetting p L C D) (i : Fin C.1) :
    LaneVotes.IsGood (7 / 10) s.correctLane (s.bits i) (s.inputBundles i) := by
  classical
  have hpair : s.correctLane (.inl (encodePointPair D (s.ciphertexts i))) (s.bits i) :=
    ⟨s.ciphertexts i, rfl, s.ciphertextShifts i⟩
  simp only [LaneVotes.IsGood, LaneVotes.correctCount, LevelledLaneSetting.inputBundles,
    List.length_singleton, List.filter_cons, decide_eq_true hpair, ite_true, List.filter_nil,
    Nat.cast_one, mul_one]
  norm_num

theorem tagged_bundle_good_iff (s : LevelledLaneSetting p L C D)
    (node : LevelledNode C) (hLayer : node.1 < L + 1) (lanes : List (Lane p.grid)) :
    s.goodBundle node lanes ↔ LaneVotes.IsGood (7 / 10) s.correctLane (s.nodeValue node)
      (lanes.map fun lane => .inr (node.1, lane)) := by
  classical
  have hCorrect (lane : Lane p.grid) :
      s.correctLane (.inr (node.1, lane)) (s.nodeValue node) ↔
        lane.read (s.key.secrets ⟨node.1, hLayer⟩).val = s.nodeValue node := by
    change (∃ h : node.1 < L + 1,
      lane.read (s.key.secrets ⟨node.1, h⟩).val = s.nodeValue node) ↔ _
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hLayer, h⟩⟩
  have hGood : LaneVotes.IsGood (7 / 10) s.correctLane (s.nodeValue node)
      (lanes.map fun lane => .inr (node.1, lane)) ↔
    LaneVotes.IsGood (7 / 10) (fun lane bit =>
      lane.read (s.key.secrets ⟨node.1, hLayer⟩).val = bit) (s.nodeValue node) lanes := by
    simp only [LaneVotes.IsGood, LaneVotes.correctCount, List.length_map, List.filter_map,
      Function.comp_def]
    have hFilter : (fun lane : Lane p.grid =>
        @decide (s.correctLane (.inr (node.1, lane)) (s.nodeValue node)) _) =
        fun lane => @decide (lane.read (s.key.secrets ⟨node.1, hLayer⟩).val = s.nodeValue node)
          (Classical.propDecidable _) := by
      funext lane
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hCorrect lane])
    rw [hFilter]
  rw [hGood]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hLayer, h⟩⟩

theorem levelledTrace_finite (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule) :
    (s.traceLaw schedule).support.Finite := by
  simp only [LevelledLaneSetting.traceLaw, LevelledLaneSetting.traceAndDeliveryLaw,
    LevelledLaneSetting.executionLaw, Procedure.runWithSchedule, Program.runJoint, PMF.support_map]
  exact (finite_runJointFrom_support _ _ _ _ _ _).image _ |>.image _ |>.image _

theorem levelledExecution_shape (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule)
    (r : List Bool × (List (LevelledStage p.grid) × List (Lane p.grid)))
    (hr : r ∈ (s.executionLaw schedule).support) :
    r.2.1.length = (levelledNodes C L).length ∧ r.2.2.length = p.nu ∧
      ∀ stage ∈ r.2.1, stage.lanes.length = p.nuIn (levelledNodes C L).length := by
  unfold LevelledLaneSetting.executionLaw Procedure.runWithSchedule Program.runJoint at hr
  obtain ⟨⟨_, _, out, _⟩, hOut, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  exact allLeaves_of_mem_runJointFrom _ _
    (levelledEvaluation_shape p C D.order _ s.inputWords) hOut

end Lib.GLevelled

open Lib.GLevelled

/-- The stages record the controller's own outcomes before the independent delivery draws
(g_levelled.tex, cl:g-tagged, final paragraph of the proof). -/
theorem levelledExecution_record_prefix {p : Params} {L : ℕ} {C : BooleanCircuit}
    {D : GroupAction p.b} (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule)
    (r : List Bool × (List (LevelledStage p.grid) × List (Lane p.grid)))
    (hr : r ∈ (s.executionLaw schedule).support) :
    (r.2.1.flatMap LevelledStage.record).IsPrefix r.1 := by
  unfold LevelledLaneSetting.executionLaw Procedure.runWithSchedule Program.runJoint at hr
  obtain ⟨⟨history, record, ⟨stages, delivered⟩, post⟩, hOut, rfl⟩ :=
    (PMF.mem_support_map_iff _ _ _).mp hr
  exact levelledEvaluation_record p C D.order _ s.inputWords D.coherentGate
    (schedule p.b D.pointBits D.pp) (history, record, (stages, delivered), post) hOut

/-- The final choices are independent uniform indices conditional on the completed internal
trace (g_levelled.tex, cons:g-levelled step 4 and lem:g-correct part (a)). -/
theorem levelledTrace_delivery_product {p : Params} {L : ℕ} {C : BooleanCircuit}
    {D : GroupAction p.b} (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule) :
    s.traceAndDeliveryLaw schedule = (s.traceLaw schedule).bind (fun run =>
      (LevelledLaneSetting.deliveryLaw run).map (run, ·)) := by
  rw [levelledTraceAndDelivery_eq_bind, levelledTrace_eq_stageLaw, PMF.bind_map]
  rfl

/-- The encoded well-formed evaluation key parses to the typed runner with matching fields
(g_levelled.tex, cons:g-levelled and cl:g-tagged). -/
theorem levelledEval_of_setting (F : ActionFamily) {p : Params} {L : ℕ}
    {C : BooleanCircuit} {D : GroupAction p.b} (hValid : F.ValidDescription D)
    (s : LevelledLaneSetting p L C D) :
    (levelledScheme F).evaluate p.lam s.key.words.evalKey (some C) s.inputWords =
      EvalProcedure.ofRaw F p.b D.pointBits D.pp
        ⟨s.procedure.qubits, (bundleWord ∘ Prod.snd) <$> s.procedure.program⟩ := by
  have hDesc : F.description p.b D.pp = some D := hValid
  have hp : D.pp.length = F.descriptionBits p.b :=
    F.descriptionWidth _ _ ((F.descriptionSupport _ _).mpr ⟨D, hDesc⟩)
  have hw : D.pointBits = F.pointBits p.b := F.pointWidth _ _ _ hDesc
  have hi : C.1 = s.inputWords.length := by
    simp only [LevelledLaneSetting.inputWords, List.length_ofFn]
  change levelledEval F p s.key.words.evalKey (some C) s.inputWords = _
  unfold levelledEval
  rw [Lib.GInfraAlt.readLevelledEvalKey_words s.key]
  simp only [hp, hw, s.depthPermitted, hi, and_self, ite_true]
  rfl
/-- Projection of the typed runner gives the ciphertext and its controller record
(g_levelled.tex, cons:g-levelled and cl:g-tagged). -/
theorem levelledExecution_controller_eq (F : ActionFamily) {p : Params} {L : ℕ}
    {C : BooleanCircuit} {D : GroupAction p.b} (hValid : F.ValidDescription D)
    (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule) :
    ((levelledScheme F).evaluate p.lam s.key.words.evalKey (some C) s.inputWords).runController schedule =
      (s.executionLaw schedule).map (fun (record, _, delivered) => (record, bundleWord delivered)) := by
  have hDesc : F.description p.b D.pp = some D := hValid
  rw [levelledEval_of_setting F hValid s]
  unfold EvalProcedure.runController EvalProcedure.run
  simp only [EvalProcedure.ofRaw, EvalProcedure.idealGate, hDesc, Option.bind_some, dite_true]
  unfold LevelledLaneSetting.executionLaw Procedure.runWithSchedule Program.runJoint
  change (Program.runJointFrom D.coherentGate (schedule p.b D.pointBits D.pp)
    ((bundleWord ∘ Prod.snd) <$> s.procedure.program) s.procedure.initialState [] []).map
    (fun r => (r.1, r.2.2.1)) = _
  rw [runJointFrom_map, PMF.map_comp, PMF.map_comp]
  rfl

/-- Both records have the same ciphertext projection from a single fixed schedule. -/
theorem levelledEval_output_eq (F : ActionFamily) {p : Params} {L : ℕ}
    {C : BooleanCircuit} {D : GroupAction p.b} (hValid : F.ValidDescription D)
    (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule) :
    ((levelledScheme F).runEvalWithSchedule p.lam schedule s.key.words.evalKey C s.inputWords).map
        Prod.snd = (s.executionLaw schedule).map (bundleWord ∘ Prod.snd ∘ Prod.snd) := by
  unfold QuantumScheme.runEvalWithSchedule
  let proc := (levelledScheme F).evaluate p.lam s.key.words.evalKey (some C) s.inputWords
  have h : (proc.runRecorded schedule).map Prod.snd = (proc.runController schedule).map Prod.snd := by
    simp only [EvalProcedure.runRecorded, EvalProcedure.runController, PMF.map_comp]
    rfl
  rw [h]
  change (((levelledScheme F).evaluate p.lam s.key.words.evalKey (some C) s.inputWords).runController
    schedule).map Prod.snd = _
  rw [levelledExecution_controller_eq F hValid s schedule, PMF.map_comp]
  rfl

theorem cl_g_tagged : Statements.cl_g_tagged := by
  intro F p _ L C D hD s schedule nodes law
  refine ⟨levelledVoteCircuit_spec s, given_bundle_good s, ?_, nuIn_pos p nodes.length,
    levelledTrace_finite s schedule, ?_, levelledTrace_delivery_product s schedule,
    levelledExecution_controller_eq F hD s schedule⟩
  · intro u lanes
    exact tagged_bundle_good_iff s (nodes.get u)
      (Nat.lt_succ_of_le (levelledNodes_layer_le (List.get_mem _ u))) lanes
  · intro r hr
    rcases levelledExecution_shape s schedule r hr with ⟨hstages, hdelivered, hwidth⟩
    exact ⟨hstages, hdelivered, hwidth, levelledExecution_record_prefix s schedule r hr⟩

end LevelledHE
end
