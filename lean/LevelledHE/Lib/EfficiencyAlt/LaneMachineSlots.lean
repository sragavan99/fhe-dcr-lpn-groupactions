module

public import LevelledHE.Lib.EfficiencyAlt.LaneMachine
import LevelledHE.Sanity.SlotCost

/-! Fusing each fresh slot draw with the application of that slot. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability
open LevelledHE.Lib.Efficiency (drawRun_pure drawRun_bind)

private noncomputable def applySlotRow {π : TransitionParams} (key : TransitionPublic π)
    (gates : List LevelGate) (below : List ℕ) (raw : List (SlotCoins π)) : List ℕ :=
  gates.mapIdx fun i gate =>
    slotOutput key (gate.toSlot below) (raw.getD i fun _ => zeroDecCoins π)

private theorem apply_slot_row_cons {π : TransitionParams} (key : TransitionPublic π)
    (gate : LevelGate) (gates : List LevelGate) (below : List ℕ)
    (coins : SlotCoins π) (raw : List (SlotCoins π)) :
    applySlotRow key (gate :: gates) below (coins :: raw) =
      slotOutput key (gate.toSlot below) coins :: applySlotRow key gates below raw := by
  simp only [applySlotRow, List.mapIdx_cons, List.getD_cons_zero, List.getD_cons_succ]

private theorem slot_drawn_for_gate (S : LevelledSetup) (lam : ℕ) (key : TransitionData)
    (gate : LevelGate) (below : List ℕ) :
    S.slotDrawn (lam, key, gate.toSlot below) =
      (do
        let coins ← (drawSlotCoins (S.tp lam) gate).run
        pure (slotOutput (key.toPublic (S.tp lam)) (gate.toSlot below) coins)) := by
  rw [Sanity.SlotCost.slotDrawn_eq_lane, drawRun_bind]
  simp only [drawRun_pure]
  cases gate <;> rfl

private theorem row_slots_eq (S : LevelledSetup) (lam : ℕ) (key : TransitionData)
    (gates : List LevelGate) (below : List ℕ) :
    gates.mapM (fun gate => S.slotDrawn (lam, key, gate.toSlot below)) =
      (do
        let coins ← gates.mapM (fun gate => (drawSlotCoins (S.tp lam) gate).run)
        pure (applySlotRow (key.toPublic (S.tp lam)) gates below coins)) := by
  induction gates with
  | nil => simp [applySlotRow]
  | cons gate gates ih =>
    simp only [List.mapM_cons, slot_drawn_for_gate S lam key gate, ih, bind_assoc, pure_bind,
      apply_slot_row_cons]

/-- Sequential runner that sends each gate, its concrete operands and the current transition key
to the drawn-slot computation. A positive number of remaining levels with no gates produces
an empty list, as the default empty level does in `runSlots`. -/
noncomputable def runSlotRows (S : LevelledSetup) (lam : ℕ) :
    List TransitionData → List (List LevelGate) → List ℕ → ℕ → ProbComp (List ℕ)
  | _, _, below, 0 => pure below
  | _, [], _, _ + 1 => pure []
  | keys, gates :: rest, below, n + 1 => do
    let next ← gates.mapM fun gate =>
      S.slotDrawn (lam, keys.headD default, gate.toSlot below)
    runSlotRows S lam keys.tail rest next n

private def rowCoins (π : TransitionParams) (raw : List (List (SlotCoins π))) :
    ℕ → ℕ → SlotCoins π :=
  fun i j => (raw.getD i []).getD j (fun _ => zeroDecCoins π)

private theorem run_slots_cons {π : TransitionParams} (keys : ℕ → TransitionPublic π)
    (gates : List LevelGate) (rows : List (List LevelGate)) (below : List ℕ)
    (coins : List (SlotCoins π)) (raw : List (List (SlotCoins π))) (n inputs : ℕ) :
    runSlots keys ⟨inputs, gates :: rows⟩ below (rowCoins π (coins :: raw)) (n + 1) =
      runSlots (fun i => keys (i + 1)) ⟨inputs, rows⟩ (applySlotRow (keys 0) gates below coins)
        (rowCoins π raw) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [runSlots]
    conv_rhs => rw [runSlots]
    rw [List.getD_cons_succ, ih]
    rfl

private theorem run_slots_nil {π : TransitionParams} (keys : ℕ → TransitionPublic π)
    (below : List ℕ) (coins : ℕ → ℕ → SlotCoins π) (n inputs : ℕ) :
    runSlots keys ⟨inputs, []⟩ below coins (n + 1) = [] := rfl

private theorem key_tail_getD (keys : List TransitionData) (i : ℕ) :
    keys.tail.getD i default = keys.getD (i + 1) default := by
  cases keys <;> rfl

private theorem run_slot_rows_eq_eval (S : LevelledSetup) (lam : ℕ) (keys : List TransitionData)
    (rows : List (List LevelGate)) (below : List ℕ) (n inputs : ℕ) :
    ProbComp.eval (runSlotRows S lam keys rows below n) =
      ProbComp.eval (do
        let raw ← rows.mapM (fun gates => gates.mapM fun gate => (drawSlotCoins (S.tp lam) gate).run)
        pure (runSlots (fun i => (keys.getD i default).toPublic (S.tp lam)) ⟨inputs, rows⟩ below
          (rowCoins (S.tp lam) raw) n)) := by
  induction n generalizing keys rows below with
  | zero =>
    simp only [runSlotRows, runSlots, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  | succ n ih =>
    cases rows with
    | nil => simp only [runSlotRows, List.mapM_nil, pure_bind, run_slots_nil]
    | cons gates rows =>
      simp only [runSlotRows, row_slots_eq S lam, List.mapM_cons, bind_assoc, pure_bind,
        ProbComp.eval_bind, List.headD_eq_getD]
      congr 1
      funext coins
      rw [ih]
      simp only [run_slots_cons, key_tail_getD, ProbComp.eval_bind]

/-- The serial execution has exactly the capped distribution of the original lane runner,
even when the number of requested levels and the circuit's layer count differ. -/
theorem run_slot_rows_eq_laneRun (S : LevelledSetup) (lam : ℕ) (keys : List TransitionData)
    (C : LeveledCircuit) (below : List ℕ) (n : ℕ) :
    ProbComp.eval ((fun out : List ℕ => out.getD 0 0) <$> runSlotRows S lam keys C.layers below n) =
      ProbComp.eval ((laneRun (S.tp lam) n
        (fun i => (keys.getD i default).toPublic (S.tp lam)) C below).run) := by
  rcases C with ⟨inputs, rows⟩
  unfold laneRun drawRunCoins
  simp only [drawRun_bind, drawRun_pure, bind_assoc, pure_bind, ProbComp.eval_map,
    run_slot_rows_eq_eval S lam keys rows below n inputs, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]
  rw [LevelledHE.Lib.Efficiency.drawRun_mapM]
  simp only [LevelledHE.Lib.Efficiency.drawRun_mapM]
  rfl

/-- Execute the prepared lane by making each slot call when its operands are available. -/
noncomputable def preparedLaneSerial (S : LevelledSetup) (a : LaneInput) : ProbComp ℕ := do
  let selected ← (selectLaneRows a.operands).run
  let C := laneGeneratedCircuit S a selected
  (fun out : List ℕ => out.getD 0 0) <$>
    runSlotRows S a.lam a.transitions C.layers a.keyBits a.levels

/-- Serial slot calls and pre-drawing the independent coins give the same output distribution. -/
theorem prepared_lane_serial_eval (S : LevelledSetup) (a : LaneInput) :
    ProbComp.eval (preparedLaneSerial S a) = ProbComp.eval (preparedLane S a) := by
  unfold preparedLaneSerial preparedLane
  rw [drawRun_bind, ProbComp.eval_bind, ProbComp.eval_bind]
  congr 1
  funext selected
  exact run_slot_rows_eq_laneRun S a.lam a.transitions
    (laneGeneratedCircuit S a selected) a.keyBits a.levels

end LevelledHE.Lib.EfficiencyAlt

end
