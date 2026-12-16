module

public import LevelledHE.Lib.GCycleAlt.ClosedSlotMachine
public import LevelledHE.Lib.GSetupAlt.PhaseGateTrace

/-! # Wire addresses in a closed evaluator bundle -/

@[expose] public section

namespace LevelledHE.Lib.GCycleAlt

open G Lib.GClosed Lib.GSetupAlt

private theorem trace_map_mapM {α β γ : Type} (f : α → CommandTrace β) (g : β → γ)
    (xs : List α) : List.map g <$> xs.mapM f = xs.mapM (fun a => g <$> f a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, map_bind, map_pure, List.map_cons, bind_map_left]
    rw [← ih]
    simp only [bind_map_left]

set_option maxRecDepth 4096 in
private theorem cast_slot_base {stages slots capacity lanes : ℕ} (bound : lanes ≤ capacity)
    (u : Fin stages) (i : Fin lanes) :
    (Fin.val ∘ P2.blockWires (finProdFinEquiv (u, Fin.castLE bound i)) : Fin slots → ℕ) =
      fun w => (u.val * capacity + i.val) * slots + w.val := by
  funext w
  calc
    _ = (u.val * capacity + (Fin.castLE bound i).val) * slots + w.val :=
      closedSlotWires_val u (Fin.castLE bound i) w
    _ = _ := congrArg (fun index => (u.val * capacity + index) * slots + w.val) (Fin.val_castLE bound i)

/-- A lane's local wire address is shifted by the base of that lane in its stage. -/
theorem closedStageSlot_base (p : Params) (width stages : ℕ) (u : Fin stages)
    (i : Fin (closedLaneCount p u)) :
    (Fin.val ∘ closedStageSlot (width := width) p u i) =
      (fun w => closedSlotBase p width stages u.val i.val + w.val) :=
  @cast_slot_base stages (closedSlotWidth p width stages) (closedLaneCapacity p stages) (closedLaneCount p u)
    (closedLaneCount_le p u) u i

/-- Replay each lane of a closed evaluator bundle at that lane's actual wire offset. -/
theorem branch_closedBundleReplay (p : Params) (width stages : ℕ) (u : Fin stages)
    (lane : P2.Program p.b width (closedSlotWidth p width stages) (Lane p.grid))
    (replay : ℕ → CommandTrace (List Bool))
    (hlane : ∀ base : ℕ, ProgramTrace.branch (fun w => base + w.val) (Lane.word <$> lane) = replay base) :
    List.map Lane.word <$> ProgramTrace.branch Fin.val
        ((List.finRange (closedLaneCount p u)).mapM fun i => lane.rewire (closedStageSlot p u i)) =
      (List.range (closedLaneCount p u)).mapM (fun i => replay (closedSlotBase p width stages u.val i)) := by
  rw [ProgramTrace.branch_mapM, trace_map_mapM, ← List.map_coe_finRange_eq_range, List.mapM_map]
  apply congrArg (fun f : Fin (closedLaneCount p u) → CommandTrace (List Bool) =>
    (List.finRange (closedLaneCount p u)).mapM f)
  funext i
  rw [ProgramTrace.branch_rewire, ← ProgramTrace.branch_map, closedStageSlot_base]
  exact hlane _

end LevelledHE.Lib.GCycleAlt

end
