module

public import LevelledHE.Lib.EfficiencyAlt.LaneMachineInvariant
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineTidy
public import LevelledHE.Lib.Efficiency.DrawnComposition
import LevelledHE.Sanity.SlotCost
import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! A reusable tidy phase for a drawn slot and its state update. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime
open LevelledHE.Lib.Efficiency (slotWithCoins drawRun_bind drawRun_pure)

/-- The capped coin draw and the given-coin slot certificate compose as a clean phase. -/
theorem drawn_slot_tidy_of_given (S : LevelledSetup) {q : Polynomial ℕ}
    (hcoins : IsPPTOn encSlotDrawnInput encSlotInput (slotWithCoins S))
    (hgiven : DetTimedOn encSlotInput encNat S.slotComputation S.SlotSupported (fun _ a => q.eval a.1)) :
    ∃ p : Polynomial ℕ, TidyTimedOn encSlotDrawnInput encNat S.slotDrawn S.SlotDrawnSupported
      (fun _ a => p.eval (encSlotDrawnInput a).length) := by
  obtain ⟨u, hdraw⟩ := TidyTimedOn.of_isPPTOn (U := S.SlotDrawnSupported)
    (size := fun _ a => (encSlotDrawnInput a).length) hcoins ⟨Polynomial.X, fun _ _ _ => by simp⟩
  obtain ⟨c, hdet⟩ := TidyTimedOn.of_det hgiven
  obtain ⟨t, ht, ht'⟩ := hdet
  have hdet' : TidyTimedOn encSlotInput encNat (fun a => pure (S.slotComputation a))
      S.SlotSupported (fun _ a => (Polynomial.C c * (q + 1)).eval (encSlotInput a).length) := by
    refine ⟨t, ht, fun i a ha => (ht' i a ha).trans ?_⟩
    have hlen : a.1 ≤ (encSlotInput a).length := by
      simp only [encSlotInput, length_encProd, encUnary_apply, List.length_replicate]
      omega
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Polynomial.eval_mono q hlen) _)
  obtain ⟨p, h⟩ := hdraw.bind_polynomial hdet' (fun _ a ha b hb => by
    rw [slotWithCoins, ProbComp.eval_map] at hb
    obtain ⟨coins, hcoins, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    exact Sanity.SlotCost.slotDrawn_outcome S a ha coins hcoins)
  refine ⟨p, h.congr fun ⟨lam, d, g⟩ => ?_⟩
  rw [LevelledSetup.slotDrawn, drawRun_bind, slotWithCoins, bind_map_left]
  simp only [drawRun_pure]

private theorem level_gate_to_slot_polyTime :
    ComputableInPolyTime (fun p : List ℕ × LevelGate => p.2.toSlot p.1)
      (encProd (encList encNat) encLevelGate) encSlotGate := by
  let encVs := encList encNat
  have hn := fst encVs (encProd encNat encNat)
  have hi := snd encVs (encProd encNat encNat)
  have hNand := encSlotGate_nand_polyTime (listGetD_binary 0 hn hi.fst')
    (listGetD_binary 0 hn hi.snd')
  have hId := encSlotGate_id_polyTime (listGetD_binary 0 (fst encVs encNat) (snd encVs encNat))
  have hConst := encSlotGate_const_polyTime (snd encVs encBool)
  exact (encLevelGate_elim_polyTime hNand hId hConst).of_enc_eq (fun p => by cases p.2 <;> rfl)

/-- The next action, with the commit marker as the completed-state default. -/
def laneSlotHead (s : LaneSlotState) : LaneSlotAction :=
  s.actions.headD none

/-- True when the current action calls the drawn-slot machine. -/
def laneSlotHasGate (s : LaneSlotState) : Bool :=
  (laneSlotHead s).isSome

/-- The branch that commits an accumulated row, or returns the finished state. -/
def laneSlotNoGate (s : LaneSlotState) : LaneSlotState :=
  if s.actions.isEmpty then s else laneSlotCommit s s.actions.tail

/-- The data passed to a drawn slot when the next action is a gate. -/
def laneSlotArgs (s : LaneSlotState) : ℕ × TransitionData × SlotGate :=
  (s.lam, s.keys.headD default, (laneSlotHead s |>.getD (.const false)).toSlot s.below)

/-- The gate branch draws one residue and appends it to the reversed current row. -/
noncomputable def laneSlotWithGate (S : LevelledSetup) (s : LaneSlotState) : ProbComp LaneSlotState :=
  (laneSlotStore s s.actions.tail) <$> S.slotDrawn (laneSlotArgs s)

theorem lane_slot_step_eq_if (S : LevelledSetup) (s : LaneSlotState) :
    laneSlotStep S s = if laneSlotHasGate s then laneSlotWithGate S s else pure (laneSlotNoGate s) := by
  cases h : s.actions with
  | nil => simp [h, laneSlotStep, laneSlotHasGate, laneSlotHead, laneSlotNoGate]
  | cons act rest =>
    cases act <;>
      simp [h, laneSlotStep, laneSlotHasGate, laneSlotHead, laneSlotNoGate, laneSlotWithGate, laneSlotArgs]

private theorem lane_slot_head_polyTime :
    ComputableInPolyTime laneSlotHead encLaneSlotState encLaneSlotAction :=
  listHeadDWithInput (encLaneSlotState_actions_polyTime id') (const none)

theorem lane_slot_has_gate_polyTime :
    ComputableInPolyTime laneSlotHasGate encLaneSlotState encBool :=
  optionIsSome lane_slot_head_polyTime

theorem lane_slot_no_gate_polyTime :
    ComputableInPolyTime laneSlotNoGate encLaneSlotState encLaneSlotState := by
  have ha := encLaneSlotState_actions_polyTime id'
  have hk := encLaneSlotState_keys_polyTime id'
  have hb := encLaneSlotState_doneRev_polyTime id'
  exact ite ((listIsEmpty' encLaneSlotAction).comp ha) id'
    (encLaneSlotState_mk_polyTime (encLaneSlotState_lam_polyTime id')
      ((listTail encTransitionData).comp hk) ((listTail encLaneSlotAction).comp ha)
      ((listReverse encNat).comp hb) (const []))

private theorem lane_slot_args_polyTime :
    ComputableInPolyTime laneSlotArgs encLaneSlotState encSlotDrawnInput := by
  have ha := encLaneSlotState_lam_polyTime id'
  have hk := listHeadDWithInput (encLaneSlotState_keys_polyTime id') (const default)
  have hg := optionGetDWithInput lane_slot_head_polyTime (const (.const false))
  have hb := encLaneSlotState_below_polyTime id'
  exact ha.prod (hk.prod (level_gate_to_slot_polyTime.comp (hb.prod hg)))

private theorem lane_slot_store_polyTime :
    ComputableInPolyTime (fun a : LaneSlotState × ℕ => laneSlotStore a.1 a.1.actions.tail a.2)
      (encProd encLaneSlotState encNat) encLaneSlotState := by
  have ha := fst encLaneSlotState encNat
  have ht := (listTail encLaneSlotAction).comp (encLaneSlotState_actions_polyTime ha)
  have hb := encLaneSlotState_below_polyTime ha
  have hn := cons' (snd encLaneSlotState encNat) (encLaneSlotState_doneRev_polyTime ha)
  exact encLaneSlotState_mk_polyTime (encLaneSlotState_lam_polyTime ha)
    (encLaneSlotState_keys_polyTime ha) ht hb hn

theorem lane_slot_with_gate_tidy (S : LevelledSetup) {p : Polynomial ℕ}
    (hslot : TidyTimedOn encSlotDrawnInput encNat S.slotDrawn S.SlotDrawnSupported
      (fun _ a => p.eval (encSlotDrawnInput a).length)) :
    ∃ r : Polynomial ℕ, TidyTimedOn encLaneSlotState encLaneSlotState (laneSlotWithGate S)
      (fun _ : Unit => {a | LaneSlotReady S a ∧ laneSlotHasGate a})
      (fun _ a => r.eval (encLaneSlotState a).length) := by
  let V : Unit → Set LaneSlotState := fun _ => {a | LaneSlotReady S a ∧ laneSlotHasGate a}
  obtain ⟨r, hdraw⟩ := hslot.preprocess_polytime (U := V) lane_slot_args_polyTime (fun _ a ha => by
    obtain ⟨hs, hg⟩ := ha
    cases ha : a.actions with
    | nil => simp [laneSlotHasGate, laneSlotHead, ha] at hg
    | cons act rest =>
      cases act with
      | none => simp [laneSlotHasGate, laneSlotHead, ha] at hg
      | some gate =>
        simpa only [laneSlotArgs, laneSlotHead, ha, List.headD_cons, Option.getD_some]
          using lane_slot_ready_query S a gate rest hs ha)
  obtain ⟨k, hkeep⟩ := hdraw.pair (id' (encIn := encLaneSlotState))
  have hkeep' : TidyTimedOn encLaneSlotState (encProd encLaneSlotState encNat)
      (fun a => (fun c => (a, c)) <$> S.slotDrawn (laneSlotArgs a)) V
      (fun _ a => (k + r).eval (encLaneSlotState a).length) := by
    simpa only [Polynomial.eval_add] using hkeep
  obtain ⟨w, hw⟩ := hkeep'.map_polytime lane_slot_store_polyTime
  refine ⟨w, hw.congr fun a => ?_⟩
  simp only [laneSlotWithGate, Functor.map_map]

/-- The slot action runs within a polynomial of its encoded state whenever the keys and row
registers satisfy the slot-chain invariant. Its semantics are exact on all typed states. -/
theorem lane_slot_step_tidy (S : LevelledSetup) {p : Polynomial ℕ}
    (hslot : TidyTimedOn encSlotDrawnInput encNat S.slotDrawn S.SlotDrawnSupported
      (fun _ a => p.eval (encSlotDrawnInput a).length)) :
    ∃ r : Polynomial ℕ, TidyTimedOn encLaneSlotState encLaneSlotState (laneSlotStep S)
      (fun _ : Unit => {a | LaneSlotReady S a}) (fun _ a => r.eval (encLaneSlotState a).length) := by
  obtain ⟨p, hy⟩ := lane_slot_with_gate_tidy S hslot
  obtain ⟨q, hn⟩ := TidyTimedOn.of_polyTime (U := fun _ : Unit => Set.univ) lane_slot_no_gate_polyTime
  obtain ⟨r, h⟩ := TidyTimedOn.cond_polynomial lane_slot_has_gate_polyTime hy hn
    (U := fun _ : Unit => {a | LaneSlotReady S a}) (fun _ a ha => by
      cases h : laneSlotHasGate a <;> simp_all)
  exact ⟨r, h.congr fun a => by rw [lane_slot_step_eq_if]⟩

end LevelledHE.Lib.EfficiencyAlt

end
