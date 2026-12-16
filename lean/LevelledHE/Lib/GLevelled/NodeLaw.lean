module

public import LevelledHE.Lib.GLevelled.StageLaw
public import LevelledHE.Lib.GLevelled.StageCondition

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Cslib.Probability
open P2 (BooleanCircuit)
open Lib.GCycle

variable {p : Params} {C : BooleanCircuit} {L : ℕ} {D : GroupAction p.b}

private theorem stage_eq_of_record_and_lanes {grid : Grid} {count : ℕ}
    (left right : LevelledStage grid)
    (hl : left.lanes.length = count) (hr : right.lanes.length = count)
    (hrecord : left.record = right.record)
    (hlanes : ∀ j : Fin count,
      left.lanes[j.val]?.getD (zeroLane grid) = right.lanes[j.val]?.getD (zeroLane grid)) :
    left = right := by
  have he : left.lanes = right.lanes := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < count
    · have hh := hlanes ⟨j, hj⟩
      have hjl : j < left.lanes.length := hl.symm ▸ hj
      have hjr : j < right.lanes.length := hr.symm ▸ hj
      simp only [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjr, Option.getD_some] at hh ⊢
      exact congrArg some hh
    · rw [List.getElem?_eq_none (hl.symm ▸ Nat.le_of_not_lt hj),
        List.getElem?_eq_none (hr.symm ▸ Nat.le_of_not_lt hj)]
  cases left
  cases right
  exact congrArg₂ LevelledStage.mk hrecord he

private theorem taggedHistory_eq_iff (p : Params) (C : BooleanCircuit) (L width : ℕ)
    (u : Fin (levelledNodes C L).length)
    (left right tailLeft tailRight : List (LevelledStage p.grid))
    (hl : left.length = u.val) (hr : right.length = u.val)
    (hwl : ∀ a ∈ left, a.lanes.length = p.nuIn (levelledNodes C L).length)
    (hwr : ∀ a ∈ right, a.lanes.length = p.nuIn (levelledNodes C L).length) :
    (LevelledLaneSetting.taggedTrace p C L width (left ++ tailLeft)).historyBefore u =
      (LevelledLaneSetting.taggedTrace p C L width (right ++ tailRight)).historyBefore u ↔
        left = right := by
  let count := p.nuIn (levelledNodes C L).length
  have hstage (v : Fin u.val) (h : (LevelledLaneSetting.taggedTrace p C L width
      (left ++ tailLeft)).historyBefore u =
      (LevelledLaneSetting.taggedTrace p C L width (right ++ tailRight)).historyBefore u) :
      left[v.val]'(hl.symm ▸ v.isLt) = right[v.val]'(hr.symm ▸ v.isLt) := by
    have hv := congrFun (congrArg Prod.snd h) v
    have hvl : v.val < left.length := hl.symm ▸ v.isLt
    have hvr : v.val < right.length := hr.symm ▸ v.isLt
    simp only [LaneVotes.Trace.historyBefore, LevelledLaneSetting.taggedTrace,
      List.getElem?_append_left hvl, List.getElem?_append_left hvr,
      List.getElem?_eq_getElem hvl, List.getElem?_eq_getElem hvr, Option.getD_some] at hv
    refine stage_eq_of_record_and_lanes _ _ (hwl _ (List.getElem_mem _)) (hwr _ (List.getElem_mem _))
      (congrArg Prod.fst hv) (fun j => ?_)
    have hj := congrFun (congrArg Prod.snd hv) j
    exact congrArg Prod.snd (Sum.inr.inj hj)
  constructor
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i < u.val
    · rw [List.getElem?_eq_getElem (hl.symm ▸ hi), List.getElem?_eq_getElem (hr.symm ▸ hi)]
      exact congrArg some (hstage ⟨i, hi⟩ h)
    · rw [List.getElem?_eq_none (hl.symm ▸ Nat.le_of_not_lt hi),
        List.getElem?_eq_none (hr.symm ▸ Nat.le_of_not_lt hi)]
  · intro he
    subst right
    unfold LaneVotes.Trace.historyBefore
    congr 1
    funext v
    have hv : v.val < left.length := hl.symm ▸ v.isLt
    simp only [LevelledLaneSetting.taggedTrace, List.getElem?_append_left hv]

private theorem taggedTrace_get_current (p : Params) (C : BooleanCircuit) (L width : ℕ)
    (u : Fin (levelledNodes C L).length)
    (prior : List (LevelledStage p.grid)) (current : LevelledStage p.grid)
    (suffix : List (LevelledStage p.grid)) (hprior : prior.length = u.val) :
    ((LevelledLaneSetting.taggedTrace p C L width (prior ++ current :: suffix)).stages u).2 =
      fun j => .inr (((levelledNodes C L).get u).1, current.lanes[j.val]?.getD (zeroLane p.grid)) := by
  have hget : (prior ++ current :: suffix)[u.val]? = some current := by
    rw [← hprior, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  simp only [LevelledLaneSetting.taggedTrace, hget, Option.getD_some]

theorem levelledStageLaw_eq_appendFold (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule) :
    levelledStageLaw s schedule =
      appendStageFold (levelledStageStep s schedule) (List.finRange (levelledNodes C L).length) [] :=
  levelledStageLaw_eq_fold s schedule

private theorem stageLaneLaw_vector (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule)
    (past : List (LevelledStage p.grid)) (u : Fin (levelledNodes C L).length) :
    let count := p.nuIn (levelledNodes C L).length
    (levelledStageStep s schedule past u).map (fun stage (i : Fin count) =>
      stage.lanes[i.val]?.getD (zeroLane p.grid)) =
      PMF.pi (fun _ : Fin count => levelledSingleLaneLaw s schedule past u) := by
  let count := p.nuIn (levelledNodes C L).length
  change (levelledStageStep s schedule past u).map
    ((fun xs (i : Fin count) => xs[i.val]?.getD (zeroLane p.grid)) ∘ LevelledStage.lanes) = _
  rw [← PMF.map_comp, levelledStageStep_laneLaw, PMF.map_comp]
  convert PMF.map_id (PMF.pi (fun _ : Fin count => levelledSingleLaneLaw s schedule past u)) using 2
  funext lanes j
  have hj : j.val < p.nuIn (levelledNodes C L).length := j.isLt
  simp only [Function.comp_apply, List.getElem?_ofFn, hj, dite_true, Option.getD_some, id_eq]
  rfl

/-- Conditioning the tagged trace on its past gives the product of the standalone lane laws
at that supported past. -/
theorem levelledNode_condition_laneLaw (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule)
    (u : Fin (levelledNodes C L).length) (run : (s.traceLaw schedule).support) :
    ∃ (past : List (LevelledStage p.grid)) (current : LevelledStage p.grid)
      (suffix : List (LevelledStage p.grid)),
      past.length = u.val ∧
      (∀ a ∈ past, a.lanes.length = p.nuIn (levelledNodes C L).length) ∧
      LevelledLaneSetting.taggedTrace p C L D.pointBits (past ++ current :: suffix) = run.val ∧
      let conditional := LaneVotes.Trace.conditionBefore (s.traceLaw schedule) u run
      let layer := ((levelledNodes C L).get u).1
      conditional.map (fun trace => (trace.stages u).2) =
        (PMF.pi fun _ : Fin (p.nuIn (levelledNodes C L).length) =>
          levelledSingleLaneLaw s schedule past u).map
          (fun lanes j => .inr (layer, lanes j)) := by
  let nodes := levelledNodes C L
  let count := p.nuIn nodes.length
  let indices := List.finRange nodes.length
  let atIndex := Fin.cast (List.length_finRange (n := nodes.length)).symm u
  let step := levelledStageStep s schedule
  let tag := LevelledLaneSetting.taggedTrace p C L D.pointBits
  let layer := (nodes.get u).1
  let event : Set (LevelledTrace p C L D.pointBits) := {r | r.historyBefore u = run.val.historyBefore u}
  have hIndex : indices[atIndex.val] = u := by
    rw [List.getElem_finRange]
    rfl
  have hlaw : s.traceLaw schedule = (appendStageFold step indices []).map tag := by
    rw [levelledTrace_eq_stageLaw, levelledStageLaw_eq_appendFold]
  have hRun : run.val ∈ ((appendStageFold step indices []).map tag).support := hlaw ▸ run.property
  obtain ⟨stages, hstages, htrace⟩ := (PMF.mem_support_map_iff _ _ _).mp hRun
  obtain ⟨past, hpast, current, _, suffix, hstages'⟩ :=
    appendStageFold_decompose_support step indices atIndex stages hstages
  rw [← hstages'] at htrace
  have hlength (prior : List (LevelledStage p.grid))
      (h : prior ∈ (appendStageFold step (indices.take atIndex.val) []).support) :
      prior.length = u.val := by
    have he := (appendStageFold_support step _ [] prior h).2
    rw [List.length_nil, Nat.zero_add, List.length_take_of_le atIndex.isLt.le] at he
    exact he
  have hwidth (prior : List (LevelledStage p.grid))
      (h : prior ∈ (appendStageFold step (indices.take atIndex.val) []).support) :
      ∀ a ∈ prior, a.lanes.length = count :=
    appendStageFold_support_forall step _ [] prior (fun a => a.lanes.length = count) (by simp)
      (fun prior u a ha => levelledStageStep_length s schedule prior u a ha) h
  refine ⟨past, current, suffix, hlength past hpast, hwidth past hpast, htrace, ?_⟩
  have hevent : ∃ r ∈ event, r ∈ ((appendStageFold step indices []).map tag).support :=
    ⟨run.val, rfl, hRun⟩
  let project := fun (stage : LevelledStage p.grid) (i : Fin count) =>
    (Sum.inr (layer, stage.lanes[i.val]?.getD (zeroLane p.grid)) :
        LevelledTaggedLane p.grid D.pointBits)
  have hcond := appendStageFold_condition_step step indices atIndex tag (fun r => (r.stages u).2)
    project past hpast event hevent
    (fun prior hprior a _ later => by
      change (tag (prior ++ a :: later)).historyBefore u = run.val.historyBefore u ↔ prior = past
      rw [← htrace]
      exact taggedHistory_eq_iff p C L D.pointBits u prior past (a :: later) (current :: suffix)
        (hlength prior hprior) (hlength past hpast) (hwidth prior hprior) (hwidth past hpast))
    (fun a _ later => taggedTrace_get_current p C L D.pointBits u past a later (hlength past hpast))
  rw [hIndex] at hcond
  dsimp only
  unfold LaneVotes.Trace.conditionBefore
  rw [filter_law_congr hlaw event ⟨run.val, rfl, run.property⟩ hevent, hcond]
  change (step past u).map ((fun (lanes : Fin count → Lane p.grid) j =>
    (Sum.inr (layer, lanes j) : LevelledTaggedLane p.grid D.pointBits)) ∘ (fun stage (j : Fin count) =>
      stage.lanes[j.val]?.getD (zeroLane p.grid))) = _
  rw [← PMF.map_comp, stageLaneLaw_vector]

end LevelledHE.Lib.GLevelled
end
