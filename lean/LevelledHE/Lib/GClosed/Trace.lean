module

public import LevelledHE.Defs.G.ClosedCorrectness

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib.Circuits

def closedTagStage {grid : Grid} {width n : ℕ} (stage : ClosedStage grid) :
    List Bool × (Fin n → ClosedTaggedLane grid width) :=
  (stage.record, fun i => .inr (stage.lanes[i.val]?.getD (zeroLane grid)))

def closedUntagItem {grid : Grid} {width : ℕ} : ClosedTaggedLane grid width → Option (Lane grid)
  | .inl _ => none
  | .inr lane => some lane

def closedUntagStage {grid : Grid} {width n : ℕ}
    (stage : List Bool × (Fin n → ClosedTaggedLane grid width)) : ClosedStage grid :=
  ⟨stage.1, (List.ofFn stage.2).filterMap closedUntagItem⟩

def closedTraceOfStages {grid : Grid} {width n : ℕ} (count : Fin n → ℕ)
    (stages : List (ClosedStage grid)) : LaneVotes.Trace count (ClosedTaggedLane grid width) (List Bool) :=
  ⟨[], fun u => closedTagStage (stages[u.val]?.getD default)⟩

theorem closedUntagStage_tagStage {grid : Grid} {width n : ℕ} (stage : ClosedStage grid)
    (hlen : stage.lanes.length = n) :
    closedUntagStage (closedTagStage (width := width) (n := n) stage) = stage := by
  subst n
  have hfun : (fun j : Fin stage.lanes.length => closedUntagItem
      ((closedTagStage (n := stage.lanes.length) (width := width) stage).2 j)) =
      (fun j => some (stage.lanes.get j)) := by
    funext j
    simp only [closedTagStage, closedUntagItem, List.getElem?_eq_getElem j.isLt, Option.getD_some]
    rfl
  unfold closedUntagStage
  rw [List.ofFn_eq_map, List.filterMap_map]
  change ⟨stage.record, ((List.finRange stage.lanes.length).filterMap _)⟩ = stage
  simp only [Function.comp_def, hfun, List.filterMap_eq_map', ← List.ofFn_eq_map, List.ofFn_get]

theorem closedTagStage_lanes {grid : Grid} {width n : ℕ} (stage : ClosedStage grid)
    (hlen : stage.lanes.length = n) :
    List.ofFn (closedTagStage (width := width) (n := n) stage).2 = stage.lanes.map Sum.inr := by
  subst n
  conv_rhs => rw [← List.ofFn_get stage.lanes, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [closedTagStage, List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rfl

theorem closedTraceOfStages_reconstruct {grid : Grid} {width n : ℕ} (count : Fin n → ℕ)
    (stages : List (ClosedStage grid)) (hlen : stages.length = n)
    (hwidth : ∀ u, (stages[u.val]?.getD default).lanes.length = count u) :
    (List.finRange n).map (fun u =>
      closedUntagStage ((closedTraceOfStages (width := width) count stages).stages u)) = stages := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_finRange, hlen]
  · intro i hi hj
    let u : Fin n := ⟨i, hlen ▸ hj⟩
    rw [List.getElem_map, List.getElem_finRange]
    change closedUntagStage (closedTagStage (width := width) (n := count u)
      (stages[i]?.getD default)) = stages[i]
    rw [closedUntagStage_tagStage _ (hwidth u), List.getElem?_eq_getElem hj, Option.getD_some]

theorem closedTraceOfStages_stage_at {grid : Grid} {width n : ℕ} (count : Fin n → ℕ)
    (prior : List (ClosedStage grid)) (stage : ClosedStage grid) (later : List (ClosedStage grid))
    (u : Fin n) (hlen : prior.length = u.val) :
    (closedTraceOfStages (width := width) count (prior ++ stage :: later)).stages u =
      closedTagStage stage := by
  have h : prior.length ≤ u.val := hlen.le
  simp only [closedTraceOfStages, List.getElem?_append_right h, hlen, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

theorem closedTraceOfStages_history_eq {grid : Grid} {width n : ℕ} (count : Fin n → ℕ)
    (u : Fin n) (prior past after later : List (ClosedStage grid))
    (hprior : prior.length = u.val) (hpast : past.length = u.val)
    (hl : ∀ v : Fin u.val, (prior[v.val]?.getD default).lanes.length =
      count ⟨v.val, v.isLt.trans u.isLt⟩)
    (hr : ∀ v : Fin u.val, (past[v.val]?.getD default).lanes.length =
      count ⟨v.val, v.isLt.trans u.isLt⟩) :
    (closedTraceOfStages (width := width) count (prior ++ after)).historyBefore u =
      (closedTraceOfStages (width := width) count (past ++ later)).historyBefore u ↔ prior = past := by
  have atStage (xs tail : List (ClosedStage grid)) (hx : xs.length = u.val) (v : Fin u.val) :
      (closedTraceOfStages (width := width) count (xs ++ tail)).stages ⟨v.val, v.isLt.trans u.isLt⟩ =
        closedTagStage (xs[v.val]?.getD default) := by
    have h : v.val < xs.length := by omega
    simp only [closedTraceOfStages, List.getElem?_append_left h]
  constructor
  · intro he
    apply List.ext_getElem (hprior.trans hpast.symm)
    intro i hi hj
    let v : Fin u.val := ⟨i, hprior ▸ hi⟩
    have h := congrFun (congrArg Prod.snd he) v
    change (closedTraceOfStages (width := width) count (prior ++ after)).stages
      ⟨v.val, v.isLt.trans u.isLt⟩ =
      (closedTraceOfStages (width := width) count (past ++ later)).stages
      ⟨v.val, v.isLt.trans u.isLt⟩ at h
    rw [atStage _ _ hprior v, atStage _ _ hpast v] at h
    have he' := congrArg closedUntagStage h
    rw [closedUntagStage_tagStage _ (hl v), closedUntagStage_tagStage _ (hr v)] at he'
    simpa only [v, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] using he'
  · intro he
    subst past
    unfold LaneVotes.Trace.historyBefore
    refine Prod.ext rfl ?_
    funext v
    exact (atStage prior after hprior v).trans (atStage prior later hprior v).symm

theorem closedSetting_outputFromTrace {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    {C : P2.BooleanCircuit} (s : ClosedEvalSetting F p D C) (stages : List (ClosedStage p.grid))
    (hlen : stages.length = s.gates.length)
    (hwidth : ∀ u : Fin s.gates.length,
      (stages[u.val]?.getD default).lanes.length = closedLaneCount p u) :
    s.outputFromTrace (closedTraceOfStages (closedLaneCount p) stages) =
      (stages.flatMap ClosedStage.record, closedDelivered p stages) := by
  have h := closedTraceOfStages_reconstruct (width := D.pointBits)
    (closedLaneCount p) stages hlen hwidth
  have hu : (closedUntagItem (grid := p.grid) (width := D.pointBits)) = fun item =>
      match item with
      | .inl _ => none
      | .inr lane => some lane := by
    funext item
    cases item <;> rfl
  simp only [closedUntagStage, closedTraceOfStages, closedTagStage, hu] at h
  simp only [ClosedEvalSetting.outputFromTrace, closedTraceOfStages, closedTagStage]
  exact congrArg (fun list => (list.flatMap ClosedStage.record, closedDelivered p list)) h

end LevelledHE.Lib.GClosed
end
