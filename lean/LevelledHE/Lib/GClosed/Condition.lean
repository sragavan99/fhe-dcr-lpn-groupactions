module

public import LevelledHE.Lib.GClosed.Controller
public import LevelledHE.Lib.GLevelled.StageCondition

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GLevelled Cslib.Probability

variable {F : ActionFamily} {p : Params} {D : GroupAction p.b} {C : P2.BooleanCircuit}

noncomputable def closedSettingKernel (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    (prior : List (ClosedStage p.grid)) (u : Fin s.gates.length) : PMF (ClosedStage p.grid) :=
  closedStageKernel D.coherentGate (schedule p.b D.pointBits D.pp) D.order
    (s.key.rawEvalKey D.pointBits) (closedSettingRawInput s) s.gates prior u

noncomputable def closedSettingLaneLaw (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    (prior : List (ClosedStage p.grid)) (u : Fin s.gates.length) : PMF (Lane p.grid) :=
  freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
    (closedGateLane p D.order D.pointBits (s.key.rawEvalKey D.pointBits) (closedSettingRawInput s)
      s.gates prior (s.gates.get u))

theorem closedSettingStagesLaw_eq (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule) :
    closedSettingStagesLaw s schedule =
      appendStageFold (closedSettingKernel s schedule) (List.finRange s.gates.length) [] := by
  change freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
    (closedStages p D.order D.pointBits C (s.key.rawEvalKey D.pointBits) (List.ofFn s.ciphertexts)).program = _
  rw [closedStages_output_law]
  let run (gates : List ClosedGate) := appendStageFold
    (closedStageKernel D.coherentGate (schedule p.b D.pointBits D.pp) D.order
      (s.key.rawEvalKey D.pointBits) (closedSettingRawInput s) gates) (List.finRange gates.length) []
  change run (closedGates C (fun i => (closedSettingRawInput s i.val).isFresh)) = run s.gates
  rw [closedSetting_gates_raw]

theorem closedSettingKernel_lanes (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    (prior : List (ClosedStage p.grid)) (u : Fin s.gates.length) :
    (closedSettingKernel s schedule prior u).map ClosedStage.lanes =
      (PMF.pi (fun _ : Fin (closedLaneCount p u) => closedSettingLaneLaw s schedule prior u)).map List.ofFn :=
  closedStageKernel_lanes p D.order D.pointBits (s.key.rawEvalKey D.pointBits) (closedSettingRawInput s)
    s.gates prior u D.coherentGate (schedule p.b D.pointBits D.pp)

theorem closedSettingKernel_width (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    (prior : List (ClosedStage p.grid)) (u : Fin s.gates.length) {stage : ClosedStage p.grid}
    (hs : stage ∈ (closedSettingKernel s schedule prior u).support) : stage.lanes.length = closedLaneCount p u := by
  have h : stage.lanes ∈ ((closedSettingKernel s schedule prior u).map ClosedStage.lanes).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨stage, hs, rfl⟩
  rw [closedSettingKernel_lanes] at h
  obtain ⟨tuple, _, ht⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  rw [← ht, List.length_ofFn]

private theorem appendStageFold_widths {Stage Index : Type} (kernel : List Stage → Index → PMF Stage)
    (width : Stage → ℕ) (count : Index → ℕ)
    (hstep : ∀ prior i, ∀ stage ∈ (kernel prior i).support, width stage = count i)
    (indices : List Index) (prior : List Stage) {out : List Stage}
    (hs : out ∈ (appendStageFold kernel indices prior).support) :
    out.map width = prior.map width ++ indices.map count := by
  induction indices generalizing prior with
  | nil =>
    have he : out = prior := (PMF.mem_support_pure_iff _ _).mp hs
    simp only [he, List.map_nil, List.append_nil]
  | cons i indices ih =>
    change out ∈ (((kernel prior i).map (fun stage => prior ++ [stage])).bind
      (appendStageFold kernel indices)).support at hs
    obtain ⟨next, hnext, hout⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨stage, hstage, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hnext
    have hwidth := hstep prior i stage hstage
    simpa only [List.map_append, List.map_cons, List.map_nil, hwidth, List.append_assoc,
      List.singleton_append] using ih _ hout

private theorem closedSettingPrefix_shape (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    (u : Fin s.gates.length) {prior : List (ClosedStage p.grid)}
    (hp : prior ∈ (appendStageFold (closedSettingKernel s schedule)
      ((List.finRange s.gates.length).take u.val) []).support) :
    prior.length = u.val ∧
      ∀ v : Fin u.val, (prior[v.val]?.getD default).lanes.length = closedLaneCount p ⟨v.val, v.isLt.trans u.isLt⟩ := by
  have hw := appendStageFold_widths (closedSettingKernel s schedule) (fun stage => stage.lanes.length)
    (closedLaneCount p) (fun past i _ hi => closedSettingKernel_width s schedule past i hi) _ [] hp
  have hl : prior.length = u.val := by
    have he := congrArg List.length hw
    simpa only [List.map_nil, List.nil_append, List.length_map, List.length_take, List.length_finRange,
      min_eq_left u.isLt.le] using he
  refine ⟨hl, fun v => ?_⟩
  let j : Fin s.gates.length := ⟨v.val, v.isLt.trans u.isLt⟩
  have hv : v.val < prior.length := hl.symm ▸ v.isLt
  have hfin : v.val < (List.finRange s.gates.length).length := by
    rw [List.length_finRange]
    exact j.isLt
  have hi : (List.finRange s.gates.length)[v.val] = j := by
    apply Fin.ext
    simp only [List.getElem_finRange, Fin.val_cast, j]
  have he := congrArg (fun ls : List ℕ => ls[v.val]?) hw
  simp only [List.map_nil, List.nil_append, List.getElem?_map, List.getElem?_eq_getElem hv,
    List.getElem?_take_of_lt v.isLt, List.getElem?_eq_getElem hfin, hi, Option.map_some,
    Option.some.injEq] at he
  simpa only [List.getElem?_eq_getElem hv, Option.getD_some] using he

theorem closedSettingKernel_taggedTuple (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    (prior : List (ClosedStage p.grid)) (u : Fin s.gates.length) :
    (closedSettingKernel s schedule prior u).map
      (fun stage => (closedTagStage (width := D.pointBits) (n := closedLaneCount p u) stage).2) =
      PMF.pi (fun _ : Fin (closedLaneCount p u) =>
        (closedSettingLaneLaw s schedule prior u).map Sum.inr) := by
  let n := closedLaneCount p u
  let tag (ls : List (Lane p.grid)) (i : Fin n) :
      ClosedTaggedLane p.grid D.pointBits := .inr (ls[i.val]?.getD (zeroLane p.grid))
  have hmap : (closedSettingKernel s schedule prior u).map
        (fun stage => (closedTagStage (width := D.pointBits) (n := n) stage).2) =
      ((closedSettingKernel s schedule prior u).map ClosedStage.lanes).map tag := by
    rw [PMF.map_comp]
    rfl
  rw [hmap, closedSettingKernel_lanes, PMF.map_comp, PMF.pi_map]
  apply congrArg (fun f => (PMF.pi (fun _ : Fin n => closedSettingLaneLaw s schedule prior u)).map f)
  funext tuple i
  simp only [Function.comp_apply, tag, List.getElem?_ofFn,
    dite_eq_left (show i.val < closedLaneCount p u from i.isLt), Option.getD_some]
  rfl

theorem closedSetting_conditional_tuple (s : ClosedEvalSetting F p D C) (schedule : EvalSchedule)
    (u : Fin s.gates.length) (run : (s.traceLaw schedule).support) :
    ∃ stages ∈ (closedSettingStagesLaw s schedule).support,
      closedTraceOfStages (closedLaneCount p) stages = run.val ∧
      (LaneVotes.Trace.conditionBefore (s.traceLaw schedule) u run).map (fun state => (state.stages u).2) =
        PMF.pi (fun _ : Fin (closedLaneCount p u) =>
          (closedSettingLaneLaw s schedule (stages.take u.val) u).map Sum.inr) := by
  let law := s.traceLaw schedule
  let trace (stages : List (ClosedStage p.grid)) : s.Trace := closedTraceOfStages (closedLaneCount p) stages
  let kernel := closedSettingKernel s schedule
  let indices := List.finRange s.gates.length
  let v : Fin indices.length := ⟨u.val, by simpa only [indices, List.length_finRange] using u.isLt⟩
  have hv : indices[v.val] = u := by
    change (List.finRange s.gates.length)[u.val] = u
    simp only [List.getElem_finRange]
    exact Fin.ext rfl
  have hlaw : law = (appendStageFold kernel indices []).map trace := by
    change s.traceLaw schedule = _
    rw [closedSetting_trace_law, closedSettingStagesLaw_eq]
  have hs : run.val ∈ ((appendStageFold kernel indices []).map trace).support := hlaw ▸ run.property
  obtain ⟨stages, hstages, hr⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  refine ⟨stages, (closedSettingStagesLaw_eq s schedule).symm ▸ hstages, hr, ?_⟩
  obtain ⟨past, hpast, current, _, after, hsplit⟩ :=
    appendStageFold_decompose_support kernel indices v stages hstages
  obtain ⟨hplen, hpwidth⟩ := closedSettingPrefix_shape s schedule u hpast
  have hpast_eq : stages.take u.val = past := by rw [← hsplit, List.take_left' hplen]
  let event : Set s.Trace := {x | x.historyBefore u = run.val.historyBefore u}
  have hE : ∃ x ∈ event, x ∈ ((appendStageFold kernel indices []).map trace).support := ⟨run.val, rfl, hs⟩
  have hcond := appendStageFold_condition_step kernel indices v trace (fun state => (state.stages u).2)
    (fun stage => (closedTagStage (width := D.pointBits) (n := closedLaneCount p u) stage).2)
    past hpast event hE (by
      intro prior hprior stage _ later
      obtain ⟨hlen, hwidth⟩ := closedSettingPrefix_shape s schedule u hprior
      change (trace (prior ++ stage :: later)).historyBefore u = run.val.historyBefore u ↔ _
      rw [← hr, ← hsplit]
      exact closedTraceOfStages_history_eq (closedLaneCount p) u prior past (stage :: later)
        (current :: after) hlen hplen hwidth hpwidth) (by
      intro stage _ later
      have h := closedTraceOfStages_stage_at (width := D.pointBits) (closedLaneCount p) past stage later u hplen
      exact congrArg Prod.snd h)
  rw [hpast_eq, ← closedSettingKernel_taggedTuple s schedule past u]
  rw [hv] at hcond
  unfold LaneVotes.Trace.conditionBefore
  rw [Lib.GCycle.filter_law_congr hlaw event _ hE]
  exact hcond

end LevelledHE.Lib.GClosed
end
