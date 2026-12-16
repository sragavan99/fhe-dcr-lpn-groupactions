module

public import LevelledHE.Lib.EfficiencyAlt.LaneMachineSlots
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Languages.Probabilistic.Iteration.Add

/-! One slot draw per step, with a separate action to advance each completed row. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Turing.MultiTapeTM

/-- A step either applies the indicated gate or commits the current row. -/
abbrev LaneSlotAction := Option LevelGate

abbrev encLaneSlotAction : LaneSlotAction ↪ List Bool := encSilentOption encLevelGate

/-- The suffix of transitions and actions, the previous row, and the current row in reverse. -/
structure LaneSlotState where
  lam : ℕ
  keys : List TransitionData
  actions : List LaneSlotAction
  below : List ℕ
  doneRev : List ℕ

enc_structure encLaneSlotState : LaneSlotState where
  lam : encUnary,
  keys : (encList encTransitionData),
  actions : (encList encLaneSlotAction),
  below : (encList encNat),
  doneRev : (encList encNat)

/-- The schedule follows the requested level count. A default empty row still has a commit. -/
def laneSlotActions (n : ℕ) (rows : List (List LevelGate)) : List LaneSlotAction :=
  ((List.range n).map fun i => ((rows.getD i []).map some) ++ [none]).flatten

theorem lane_slot_actions_succ (n : ℕ) (rows : List (List LevelGate)) :
    laneSlotActions (n + 1) rows =
      (rows.headD []).map some ++ none :: laneSlotActions n rows.tail := by
  unfold laneSlotActions
  rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.append_assoc, List.headD_eq_getD]
  simp only [List.singleton_append, List.map_map]
  apply congrArg (fun rest => (rows.getD 0 []).map some ++ none :: rest)
  congr 1
  apply List.map_congr_left
  intro i _
  cases rows <;> rfl

/-- Put the completed row in wire order, and advance to the next transition. -/
def laneSlotCommit (s : LaneSlotState) (actions : List LaneSlotAction) : LaneSlotState :=
  { s with keys := s.keys.tail, actions := actions, below := s.doneRev.reverse, doneRev := [] }

/-- Add one gate output to the row under construction. -/
def laneSlotStore (s : LaneSlotState) (actions : List LaneSlotAction) (c : ℕ) : LaneSlotState :=
  { s with actions := actions, doneRev := c :: s.doneRev }

/-- One action uses exactly the frozen drawn-slot program with the indicated wire values. -/
noncomputable def laneSlotStep (S : LevelledSetup) (s : LaneSlotState) : ProbComp LaneSlotState :=
  match s.actions with
  | [] => pure s
  | none :: rest => pure (laneSlotCommit s rest)
  | some g :: rest =>
    (laneSlotStore s rest) <$> S.slotDrawn (s.lam, s.keys.headD default, g.toSlot s.below)

private theorem lane_slot_iterate_row (S : LevelledSetup) (s : LaneSlotState)
    (gates : List LevelGate) (rest : List LaneSlotAction) :
    OracleComp.iterate (gates.length + 1) (laneSlotStep S)
      { s with actions := gates.map some ++ none :: rest } =
        (do
          let cs ← gates.mapM fun g => S.slotDrawn (s.lam, s.keys.headD default, g.toSlot s.below)
          pure ⟨s.lam, s.keys.tail, rest, s.doneRev.reverse ++ cs, []⟩) := by
  induction gates generalizing s with
  | nil =>
    simp only [List.length_nil, List.map_nil, List.nil_append, OracleComp.iterate_succ_bind,
      OracleComp.iterate_zero, laneSlotStep, laneSlotCommit, List.mapM_nil, pure_bind,
      List.append_nil]
  | cons g gates ih =>
    simp only [List.length_cons, List.map_cons, List.cons_append, OracleComp.iterate_succ_bind
      (gates.length + 1), laneSlotStep, bind_map_left, laneSlotStore, List.mapM_cons, bind_assoc]
    congr 1
    funext c
    have h := ih { s with doneRev := c :: s.doneRev }
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, map_pure, bind_pure_comp] at h ⊢
    exact h

/-- The slot loop's initial state retains the key and the exact scheduled actions. -/
def laneSlotInitial (lam : ℕ) (keys : List TransitionData) (rows : List (List LevelGate))
    (below : List ℕ) (n : ℕ) : LaneSlotState :=
  ⟨lam, keys, laneSlotActions n rows, below, []⟩

/-- The final previous-row register holds the result of the bounded slot loop. -/
noncomputable def laneSlotRun (S : LevelledSetup) (s : LaneSlotState) : ProbComp (List ℕ) :=
  LaneSlotState.below <$> OracleComp.iterate s.actions.length (laneSlotStep S) s

/-- Committing after each row is exactly the serial execution of the frozen slot outputs. -/
theorem lane_slot_run_eq (S : LevelledSetup) (lam : ℕ) (keys : List TransitionData)
    (rows : List (List LevelGate)) (below : List ℕ) (n : ℕ) :
    laneSlotRun S (laneSlotInitial lam keys rows below n) = runSlotRows S lam keys rows below n := by
  induction n generalizing keys rows below with
  | zero => simp [laneSlotRun, laneSlotInitial, laneSlotActions, runSlotRows]
  | succ n ih =>
    unfold laneSlotRun laneSlotInitial
    rw [lane_slot_actions_succ]
    simp only [List.length_append, List.length_map, List.length_cons]
    rw [show (rows.headD []).length + ((laneSlotActions n rows.tail).length + 1) =
      ((rows.headD []).length + 1) + (laneSlotActions n rows.tail).length by omega]
    rw [OracleComp.iterate_add]
    have hrow := lane_slot_iterate_row S ⟨lam, keys, [], below, []⟩ (rows.headD [])
      (laneSlotActions n rows.tail)
    simp only [hrow, List.reverse_nil, List.nil_append, bind_assoc, pure_bind, map_bind]
    cases rows with
    | nil =>
      simp only [List.headD_nil, List.mapM_nil, List.tail_nil, pure_bind, runSlotRows]
      change laneSlotRun S (laneSlotInitial lam keys.tail [] [] n) = pure []
      rw [ih]
      cases n <;> rfl
    | cons gates rows =>
      simp only [List.headD_cons, List.tail_cons, runSlotRows]
      congr 1
      funext next
      exact ih keys.tail rows next

end LevelledHE.Lib.EfficiencyAlt

end
