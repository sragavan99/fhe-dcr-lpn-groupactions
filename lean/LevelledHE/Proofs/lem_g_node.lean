module

public import LevelledHE.Statements.lem_g_node
public import LevelledHE.Lib.GLevelled.NodeSuccess

@[expose] public section

namespace LevelledHE

open G Cslib.Probability
open Lib.GLevelled

private theorem pi_map_mass {ι A B : Type} [Fintype ι] [Finite A]
    (law : ι → PMF A) (tag : A → B) (htag : Function.Injective tag) (tuple : ι → B) :
    ((PMF.pi law).map (fun lanes i => tag (lanes i))) tuple =
      ∏ i, ((law i).map tag) (tuple i) := by
  classical
  let lift (lanes : ι → A) := fun i => tag (lanes i)
  have hlift : Function.Injective lift := fun _ _ h => funext fun i => htag (congrFun h i)
  by_cases h : ∀ i, ∃ a, tag a = tuple i
  · choose lanes hlanes using h
    have htuple : lift lanes = tuple := funext hlanes
    rw [← htuple, PMF.map_apply_of_injective _ hlift, PMF.pi_apply]
    apply Finset.prod_congr rfl
    intro i _
    change (law i) (lanes i) = ((law i).map tag) (tag (lanes i))
    rw [PMF.map_apply_of_injective _ htag]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    rw [PMF.map_apply_eq_zero_of_forall_ne _ (fun lanes _ h => hj (lanes j) (congrFun h j))]
    have hz : ((law j).map tag) (tuple j) = 0 :=
      PMF.map_apply_eq_zero_of_forall_ne (law j) (fun a _ => hj a)
    exact (Finset.prod_eq_zero (Finset.mem_univ j) hz).symm

theorem lem_g_node : Statements.lem_g_node := by
  classical
  intro F p hP hF L C D hD s schedule hSched nodes law u run node bit hgood
  obtain ⟨past, current, suffix, hPast, hWidth, hRun, hCond⟩ :=
    levelledNode_condition_laneLaw s schedule u run
  let count := p.nuIn nodes.length
  let layer := node.1
  let single := levelledSingleLaneLaw s schedule past u
  let conditional := LaneVotes.Trace.conditionBefore law u run
  let extract (trace : LevelledTrace p C L D.pointBits) := (trace.stages u).2
  let tag (lane : Lane p.grid) : LevelledTaggedLane p.grid D.pointBits := .inr (layer, lane)
  let tagVector (lanes : Fin count → Lane p.grid) := fun j => tag (lanes j)
  let read (lane : LevelledTaggedLane p.grid D.pointBits) := decide (s.correctLane lane bit)
  let indicators := conditional.map fun trace j => read (extract trace j)
  have hVector : conditional.map extract = (PMF.pi fun _ : Fin count => single).map tagVector := hCond
  have hMarginal {A : Type} (f : LevelledTaggedLane p.grid D.pointBits → A) (j : Fin count) :
      (conditional.map extract).map (fun lanes => f (lanes j)) = single.map (f ∘ tag) := by
    rw [hVector, PMF.map_comp]
    change (PMF.pi fun _ : Fin count => single).map ((f ∘ tag) ∘ (· j)) = _
    rw [← PMF.map_comp, PMF.pi_map_eval]
  have hInd : indicators = PMF.pi (fun _ : Fin count => single.map (read ∘ tag)) := by
    change conditional.map ((fun lanes j => read (lanes j)) ∘ extract) = _
    rw [← PMF.map_comp, hVector, PMF.map_comp]
    exact (PMF.pi_map (fun _ : Fin count => single) (fun _ => read ∘ tag)).symm
  have hm (j : Fin count) : (conditional.map extract).map (· j) = single.map tag :=
    hMarginal id j
  change LevelledLaneSetting.independentAt u conditional ∧ indicators = PMF.pi (fun j => indicators.map (· j)) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro tuple
    change (conditional.map extract) tuple =
      ∏ j, ((conditional.map extract).map (· j)) (tuple j)
    simp only [hm]
    rw [hVector]
    exact pi_map_mass _ tag (fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)) tuple
  · conv_rhs => rw [hInd]
    simp only [PMF.pi_map_eval]
    exact hInd
  · have hLane := levelledSingleLane_success F hP hF hD s schedule hSched u past current suffix hPast hWidth
      (by rw [hRun]; exact hgood)
    have hLayer : layer < L + 1 := Nat.lt_succ_of_le (levelledNodes_layer_le (List.get_mem _ u))
    intro j
    let event : Set (LevelledTaggedLane p.grid D.pointBits) := {lane | s.correctLane lane bit}
    have htag : (tag ⁻¹' event) = {lane | lane.read (s.key.secrets ⟨layer, hLayer⟩).val = bit} := by
      ext lane
      exact correctLane_tag_iff s hLayer lane bit
    have hEvent :
        Pr[conditional, {trace | s.correctLane (extract trace j) bit}] =
          Pr[single, {lane | lane.read (s.key.secrets ⟨layer, hLayer⟩).val = bit}] := by
      calc
        _ = Pr[(conditional.map extract).map (· j), event] := by
          simp only [PMF.toOuterMeasure_map_apply]
          rfl
        _ = _ := by
          rw [← htag, hm j, PMF.toOuterMeasure_map_apply]
    change (if node.1 = 0 then (74 : ℝ) / 100 else 73 / 100) <
      Pr[conditional, {trace | s.correctLane (extract trace j) bit}]
    rw [hEvent]
    exact hLane

end LevelledHE
end
