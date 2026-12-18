module

public import LevelledHE.Defs.SE.SlotMachines
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineSchedule
import LevelledHE.Lib.SEInfraAlt.RangeMachine

@[expose] public section

namespace LevelledHE.Lib.SELevelledAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open SEInfraAlt (seDrawRun_bind seDrawRun_pure seDrawRun_map seDrawRun_mapM)

/-- Normalize an inner table before giving it to the slot machine. The public
table lookup already reduces each component modulo the same modulus. -/
def laneSlotTable (N : ℕ) (row : List SE.Pair) : SE.TransitionData :=
  ⟨N, row.map (SE.canonicalPair N)⟩

private theorem laneSlotTable_toPublic (π : SE.TransitionParams) (N : ℕ) (row : List SE.Pair) :
    (laneSlotTable N row).toPublic π = (SE.TransitionData.mk N row).toPublic π := by
  unfold SE.TransitionData.toPublic laneSlotTable
  congr 1
  funext I
  let j := (SE.dictionaryList π).idxOf I
  change SE.canonicalPair N ((row.map (SE.canonicalPair N)).getD j (1, 1)) =
    SE.canonicalPair N (row.getD j (1, 1))
  by_cases hj : j < row.length
  · have hm : j < (row.map (SE.canonicalPair N)).length := by simpa only [List.length_map] using hj
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hm, List.getElem_map]
    simp only [SE.canonicalPair, Nat.mod_mod]
  · have hm : (row.map (SE.canonicalPair N)).length ≤ j := by
      simpa only [List.length_map] using Nat.le_of_not_lt hj
    rw [List.getD_eq_default _ _ hm, List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]

/-- Apply the existing drawn-slot program to the concrete operands in the prior row. -/
noncomputable def laneDrawSlot (lam N : ℕ) (row below : List SE.Pair) (g : LevelGate) :
    ProbComp SE.Pair :=
  Prod.snd <$> SE.slotDrawn ⟨lam, laneSlotTable N row, SE.slotOfGate below g⟩

private theorem laneDrawSlot_eq (lam N : ℕ) (row below : List SE.Pair) (g : LevelGate) :
    laneDrawSlot lam N row below g =
      (fun c => SE.slotOutput ((SE.TransitionData.mk N row).toPublic (SE.params lam).toTransitionParams)
        (SE.slotOfGate below g) c) <$> (SE.drawSlotCoins (SE.params lam).toTransitionParams g).run := by
  unfold laneDrawSlot
  cases g <;> simp only [SE.slotDrawn, SE.slotOfGate, SE.drawSlotCoins, seDrawRun_map, Functor.map_map,
    SE.slotResult, laneSlotTable_toPublic]

theorem laneDrawSlot_range {lam N : ℕ} (hN : 0 < N) {row below : List SE.Pair} {g : LevelGate}
    {c : SE.Pair} (hc : c ∈ (laneDrawSlot lam N row below g).eval.support) : SE.PairInRange N c := by
  rw [laneDrawSlot_eq, ProbComp.eval_map, PMF.mem_support_map_iff] at hc
  obtain ⟨coins, _, rfl⟩ := hc
  let : NeZero (((SE.TransitionData.mk N row).toPublic (SE.params lam).toTransitionParams).N ^ 2) :=
    ⟨pow_ne_zero _ hN.ne'⟩
  exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩

private noncomputable def applySlotRow {π : SE.TransitionParams} (key : SE.TransitionPublic π)
    (gates : List LevelGate) (below : List SE.Pair) (raw : List (SE.SlotCoins π)) : List SE.Pair :=
  gates.mapIdx fun i g => SE.slotOutput key (SE.slotOfGate below g) (raw.getD i fun _ => SE.zeroDecCoins π)

private theorem laneDrawRow_eq (lam N : ℕ) (row below : List SE.Pair) (gates : List LevelGate) :
    (gates.mapM (laneDrawSlot lam N row below)) =
      (show ProbComp (List SE.Pair) from do
        let coins ← gates.mapM fun g => (SE.drawSlotCoins (SE.params lam).toTransitionParams g).run
        pure (applySlotRow ((SE.TransitionData.mk N row).toPublic (SE.params lam).toTransitionParams)
          gates below coins)) := by
  induction gates with
  | nil => simp [applySlotRow]
  | cons g gates ih =>
    simp only [List.mapM_cons, laneDrawSlot_eq lam N row below g, ih, bind_map_left, bind_assoc,
      pure_bind, applySlotRow, List.mapIdx_cons, List.getD_cons_zero, List.getD_cons_succ]

/-- The serial run reads a slot's operands after computing the preceding row.
As in Part I's `runSlotRows`, missing circuit layers give an empty row. -/
noncomputable def runLaneRows (lam N : ℕ) :
    List (List SE.Pair) → List (List LevelGate) → List SE.Pair → ℕ → ProbComp (List SE.Pair)
  | _, _, below, 0 => pure below
  | _, [], _, _ + 1 => pure []
  | keys, g :: gs, below, n + 1 => do
    let next ← g.mapM (laneDrawSlot lam N (keys.getD 0 []) below)
    runLaneRows lam N keys.tail gs next n

private def rowCoins (π : SE.TransitionParams) (raw : List (List (SE.SlotCoins π))) :
    ℕ → ℕ → SE.SlotCoins π :=
  fun i j => (raw.getD i []).getD j (fun _ => SE.zeroDecCoins π)

private theorem runSlots_cons {π : SE.TransitionParams} (keys : ℕ → SE.TransitionPublic π)
    (gates : List LevelGate) (rows : List (List LevelGate)) (below : List SE.Pair)
    (coins : List (SE.SlotCoins π)) (raw : List (List (SE.SlotCoins π))) (n inputs : ℕ) :
    SE.runSlots keys ⟨inputs, gates :: rows⟩ below (rowCoins π (coins :: raw)) (n + 1) =
      SE.runSlots (fun i => keys (i + 1)) ⟨inputs, rows⟩ (applySlotRow (keys 0) gates below coins)
        (rowCoins π raw) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [SE.runSlots]
    conv_rhs => rw [SE.runSlots]
    rw [List.getD_cons_succ, ih]
    rfl

private theorem runLaneRows_eval (lam N : ℕ) (keys : List (List SE.Pair))
    (rows : List (List LevelGate)) (below : List SE.Pair) (n inputs : ℕ) :
    (runLaneRows lam N keys rows below n).eval =
      (do
        let raw ← rows.mapM fun (row : List LevelGate) => row.mapM fun g =>
          (SE.drawSlotCoins (SE.params lam).toTransitionParams g).run
        pure (SE.runSlots (fun i => (SE.TransitionData.mk N (keys.getD i [])).toPublic
          (SE.params lam).toTransitionParams) ⟨inputs, rows⟩ below
            (rowCoins (SE.params lam).toTransitionParams raw) n)).eval := by
  induction n generalizing keys rows below with
  | zero =>
    simp only [runLaneRows, SE.runSlots, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  | succ n ih =>
    cases rows with
    | nil => simp only [runLaneRows, List.mapM_nil, pure_bind, SE.runSlots, List.getD_nil, List.mapIdx_nil]
    | cons gates rows =>
      simp only [runLaneRows, laneDrawRow_eq, List.mapM_cons, bind_assoc, pure_bind, ProbComp.eval_bind]
      congr 1
      funext coins
      rw [ih]
      have htail (i : ℕ) : keys.tail.getD i [] = keys.getD (i + 1) [] := by cases keys <;> rfl
      simp only [runSlots_cons, htail, ProbComp.eval_bind]

/-- Serial slot calls and pre-sampling all the independent slot coins give the
same capped law for the actual short-exponent runner, including default lookups. -/
theorem runLaneRows_eval_laneRun (lam N : ℕ) (keys : List (List SE.Pair))
    (C : LeveledCircuit) (below : List SE.Pair) (n : ℕ) :
    ((fun out : List SE.Pair => out.getD 0 (1, 1)) <$> runLaneRows lam N keys C.layers below n).eval =
      (SE.laneRun (SE.params lam).toTransitionParams n
        (fun i => (SE.TransitionData.mk N (keys.getD i [])).toPublic (SE.params lam).toTransitionParams)
        C below).run.eval := by
  rcases C with ⟨inputs, rows⟩
  simp only [SE.laneRun, SE.drawRunCoins, seDrawRun_bind, seDrawRun_pure, seDrawRun_mapM,
    bind_assoc, pure_bind, ProbComp.eval_map, runLaneRows_eval lam N keys rows below n inputs,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rfl

end LevelledHE.Lib.SELevelledAlt

end
