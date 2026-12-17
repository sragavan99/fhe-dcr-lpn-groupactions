module

public import LevelledHE.Lib.SELevelledAlt.LaneSlots
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineInvariant
import CslibFrontier.Languages.Probabilistic.Iteration.Add

@[expose] public section

namespace LevelledHE.Lib.SELevelledAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open EfficiencyAlt (LaneSlotAction encLaneSlotAction laneSlotActions lane_slot_actions_succ)

/-- The register of prior outputs stays fixed until the current row commits.
All table and pair registers use the common encoded modulus. -/
structure LaneState where
  lam : ℕ
  N : ℕ
  keys : List (List SE.Pair)
  actions : List LaneSlotAction
  below : List SE.Pair
  doneRev : List SE.Pair

enc_structure encLaneState : LaneState where
  lam : encUnary,
  N : encNat,
  keys : SE.encPairLists,
  actions : (encList encLaneSlotAction),
  below : (encList SE.encSEPair),
  doneRev : (encList SE.encSEPair)

def laneStateInitial (lam N : ℕ) (keys : List (List SE.Pair)) (rows : List (List LevelGate))
    (below : List SE.Pair) (n : ℕ) : LaneState :=
  ⟨lam, N, keys, laneSlotActions n rows, below, []⟩

def laneStateCommit (s : LaneState) (actions : List LaneSlotAction) : LaneState :=
  { s with keys := s.keys.tail, actions := actions, below := s.doneRev.reverse, doneRev := [] }

def laneStateStore (s : LaneState) (actions : List LaneSlotAction) (c : SE.Pair) : LaneState :=
  { s with actions := actions, doneRev := c :: s.doneRev }

/-- Part I's action schedule visits all gates of a row, then commits the row
and advances to the next transition. -/
noncomputable def laneStateStep (s : LaneState) : ProbComp LaneState :=
  match s.actions with
  | [] => pure s
  | none :: rest => pure (laneStateCommit s rest)
  | some g :: rest => laneStateStore s rest <$> laneDrawSlot s.lam s.N (s.keys.getD 0 []) s.below g

private theorem laneState_iterate_row (s : LaneState) (gates : List LevelGate) (rest : List LaneSlotAction) :
    OracleComp.iterate (gates.length + 1) laneStateStep
      { s with actions := gates.map some ++ none :: rest } =
        (do
          let cs ← gates.mapM (laneDrawSlot s.lam s.N (s.keys.getD 0 []) s.below)
          pure ⟨s.lam, s.N, s.keys.tail, rest, s.doneRev.reverse ++ cs, []⟩) := by
  induction gates generalizing s with
  | nil =>
    simp only [List.length_nil, List.map_nil, List.nil_append, OracleComp.iterate_succ_bind,
      OracleComp.iterate_zero, laneStateStep, laneStateCommit, List.mapM_nil, pure_bind,
      List.append_nil]
  | cons g gates ih =>
    simp only [List.length_cons, List.map_cons, List.cons_append, OracleComp.iterate_succ_bind
      (gates.length + 1), laneStateStep, bind_map_left, laneStateStore, List.mapM_cons, bind_assoc]
    congr 1
    funext c
    have h := ih { s with doneRev := c :: s.doneRev }
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, map_pure, bind_pure_comp] at h ⊢
    exact h

noncomputable def laneStateRun (s : LaneState) : ProbComp (List SE.Pair) :=
  LaneState.below <$> OracleComp.iterate s.actions.length laneStateStep s

/-- The same schedule used in Part I's `lane_slot_run_eq` computes the SE
serial runner on pair registers, including its fallback for empty layers. -/
theorem laneStateRun_eq (lam N : ℕ) (keys : List (List SE.Pair))
    (rows : List (List LevelGate)) (below : List SE.Pair) (n : ℕ) :
    laneStateRun (laneStateInitial lam N keys rows below n) = runLaneRows lam N keys rows below n := by
  induction n generalizing keys rows below with
  | zero => simp [laneStateRun, laneStateInitial, laneSlotActions, runLaneRows]
  | succ n ih =>
    unfold laneStateRun laneStateInitial
    rw [lane_slot_actions_succ]
    simp only [List.length_append, List.length_map, List.length_cons]
    rw [show (rows.headD []).length + ((laneSlotActions n rows.tail).length + 1) =
      ((rows.headD []).length + 1) + (laneSlotActions n rows.tail).length by omega]
    rw [OracleComp.iterate_add]
    have hrow := laneState_iterate_row ⟨lam, N, keys, [], below, []⟩ (rows.headD [])
      (laneSlotActions n rows.tail)
    simp only [hrow, List.reverse_nil, List.nil_append, bind_assoc, pure_bind, map_bind]
    cases rows with
    | nil =>
      simp only [List.headD_nil, List.mapM_nil, List.tail_nil, pure_bind, runLaneRows]
      change laneStateRun (laneStateInitial lam N keys.tail [] [] n) = pure []
      rw [ih]
      cases n <;> rfl
    | cons gates rows =>
      simp only [List.headD_cons, List.tail_cons, runLaneRows]
      congr 1
      funext next
      exact ih keys.tail rows next

end LevelledHE.Lib.SELevelledAlt

end
