module

public import LevelledHE.Lib.EfficiencyAlt.LaneMachineStepTime
public import LevelledHE.Lib.EfficiencyAlt.LaneMachinePrepare
import LevelledHE.Lib.EfficiencyAlt.LaneMachineStateLength
import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly
import CslibFrontier.Tactic.EncLen
import Cslib.Foundations.Data.Polynomial.Monotone

/-! The supported explicit-time certificate for the exact single-lane computation. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open ComputableInPolyTime

private theorem lane_slot_state_nonempty (a : LaneSlotState) : encLaneSlotState a ≠ [] := by
  have h : 0 < (encLaneSlotState a).length := by enc_len [encLaneSlotState_apply]
  exact List.ne_nil_of_length_pos h

private theorem lane_slot_state_count_le (a : LaneSlotState) :
    a.actions.length ≤ (encLaneSlotState a).length := by
  have h := length_le_length_encList encLaneSlotAction a.actions
  enc_len [encLaneSlotState_apply]

private theorem lane_slot_step_decreases (S : LevelledSetup) (a : LaneSlotState)
    (ha : 0 < a.actions.length) (b : LaneSlotState) (hb : b ∈ (laneSlotStep S a).eval.support) :
    b.actions.length + 1 = a.actions.length := by
  cases h : a.actions with
  | nil => simp [h] at ha
  | cons act rest =>
    cases act with
    | none =>
      rw [laneSlotStep, h, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
      subst b
      simp only [laneSlotCommit, List.length_cons]
    | some g =>
      rw [laneSlotStep, h, ProbComp.eval_map, PMF.mem_support_map_iff] at hb
      obtain ⟨c, -, rfl⟩ := hb
      simp only [laneSlotStore, List.length_cons]

private theorem lane_slot_test_polyTime :
    ComputableInPolyTime (fun a : LaneSlotState => if a.actions.length = 0 then [] else [true])
      encLaneSlotState encBits := by
  have h := (listIsEmpty' encLaneSlotAction).comp (encLaneSlotState_actions_polyTime id')
  refine (ite h (const (encOut := encBits) []) (const [true])).of_enc_eq fun a => ?_
  simp only [Function.comp_apply, List.isEmpty_iff_length_eq_zero]

private theorem lane_slot_prefix_ready (S : LevelledSetup) (a : LaneSlotState)
    (ha : LaneSlotReady S a) (i : ℕ) {b : LaneSlotState}
    (hb : b ∈ (ProbComp.eval (OracleComp.iterate i (laneSlotStep S) a)).support) : LaneSlotReady S b := by
  refine ProbComp.iterate_invariant i (laneSlotStep S) a (fun _ s => LaneSlotReady S s) ha
    (fun _ _ s hs next hn => ?_) b hb
  cases hac : s.actions with
  | nil =>
    rw [laneSlotStep, hac, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hn
    subst next
    exact hs
  | cons act rest =>
    cases act with
    | none =>
      rw [laneSlotStep, hac, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hn
      subst next
      exact lane_slot_ready_commit S s rest hs hac
    | some g =>
      rw [laneSlotStep, hac, ProbComp.eval_map, PMF.mem_support_map_iff] at hn
      obtain ⟨c, hc, rfl⟩ := hn
      exact (lane_slot_ready_store S s g rest hs hac hc).1

private theorem lane_slot_countdown_tidy (S : LevelledSetup) {p : Polynomial ℕ}
    (hslot : TidyTimedOn encSlotDrawnInput encNat S.slotDrawn S.SlotDrawnSupported
      (fun _ a => p.eval (encSlotDrawnInput a).length)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encLaneSlotState encLaneSlotState
      (fun a => OracleComp.iterate a.actions.length (laneSlotStep S) a)
      (fun _ : Unit => {a | LaneSlotReady S a}) (fun _ a => q.eval (encLaneSlotState a).length) := by
  obtain ⟨r, tStep, hStep, hStep_le⟩ := lane_slot_step_tidy S hslot
  obtain ⟨ct, dt, hTest⟩ := (IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Empty)
    lane_slot_test_polyTime).exists_tidy_clock
  obtain ⟨t, ht, hbound⟩ := tidy_countdown hStep lane_slot_state_nonempty hTest
    (lane_slot_step_decreases S)
  obtain ⟨B, hB⟩ := lane_slot_prefix_length S
  let R := Polynomial.C 2 * (Polynomial.C ct * (B + 1) ^ dt) + r.comp B
  let q := (Polynomial.X + 1) * (R + Polynomial.C 10 * B + Polynomial.C 33) +
    Polynomial.C 8 * B + Polynomial.C 17
  refine ⟨q, t, ht, ?_⟩
  intro _ a ha
  let n := (encLaneSlotState a).length
  have hsize (i : ℕ) (hi : i ≤ a.actions.length) (b : LaneSlotState)
      (hb : b ∈ (ProbComp.eval (OracleComp.iterate i (laneSlotStep S) a)).support) :
      2 * (ct * ((encLaneSlotState b).length + 1) ^ dt) + tStep b ≤ R.eval n ∧
        (encLaneSlotState b).length ≤ B.eval n := by
    have hbsize := hB a ha i hi b hb
    have hbready := lane_slot_prefix_ready S a ha i hb
    have hs := (hStep_le () b hbready).trans (Polynomial.eval_mono r hbsize)
    have htest := Nat.mul_le_mul_left ct
      (Nat.pow_le_pow_left (Nat.add_le_add_right hbsize 1) dt)
    simp only [R, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_comp]
    exact ⟨Nat.add_le_add (Nat.mul_le_mul_left _ htest) hs, hbsize⟩
  refine (hbound a (R.eval n) (B.eval n) hsize).trans ?_
  have haLen := lane_slot_state_count_le a
  simp only [q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right haLen 1)) _) _

private def laneSlotResult (s : LaneSlotState) : ℕ := s.below.getD 0 0

private theorem lane_slot_result_polyTime :
    ComputableInPolyTime laneSlotResult encLaneSlotState encNat :=
  listGetDWithInput (encLaneSlotState_below_polyTime id') (const 0) 0

/-- One clean machine realizes the exact capped lane law on every input, with polynomial time
on the supported lane inputs. The slot certificate is reused at each of the generated gates. -/
theorem prepared_lane_tidy_of_slot (S : LevelledSetup)
    (hgen : IsLaneCircuitGenerator S.nandGen S.identGen) {p : Polynomial ℕ}
    (hslot : TidyTimedOn encSlotDrawnInput encNat S.slotDrawn S.SlotDrawnSupported
      (fun _ a => p.eval (encSlotDrawnInput a).length)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encLaneInput encNat (preparedLane S)
      (fun _ : Unit => {a | LaneSupported S a}) (fun _ a => q.eval (encLaneInput a).length) := by
  obtain ⟨_, hprep⟩ := lane_prepare_tidy S hgen
  obtain ⟨_, hloop⟩ := lane_slot_countdown_tidy S hslot
  obtain ⟨_, hfinish⟩ := hloop.map_polytime lane_slot_result_polyTime
  obtain ⟨q, h⟩ := hprep.bind_polynomial hfinish (fun _ a ha b hb => lane_prepare_ready S a ha hb)
  refine ⟨q, h.congr fun a => Eq.trans ?_ (prepared_lane_serial_eval S a)⟩
  unfold lanePrepare preparedLaneSerial
  simp only [bind_assoc, pure_bind, ProbComp.eval_bind]
  congr 1
  funext selected
  let C := laneGeneratedCircuit S a selected
  have hrun := lane_slot_run_eq S a.lam a.transitions C.layers a.keyBits a.levels
  rw [← hrun]
  simp only [laneSlotRun, Functor.map_map]
  rfl

/-- The given-coin slot certificate and the strict capped coin sampler suffice for the whole
single-lane certificate used by the outer Eval schedule. -/
theorem prepared_lane_tidy (S : LevelledSetup) (hgen : IsLaneCircuitGenerator S.nandGen S.identGen)
    {p : Polynomial ℕ}
    (hcoins : IsPPTOn encSlotDrawnInput encSlotInput (LevelledHE.Lib.Efficiency.slotWithCoins S))
    (hgiven : DetTimedOn encSlotInput encNat S.slotComputation S.SlotSupported (fun _ a => p.eval a.1)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encLaneInput encNat (preparedLane S)
      (fun _ : Unit => {a | LaneSupported S a}) (fun _ a => q.eval (encLaneInput a).length) := by
  obtain ⟨_, hslot⟩ := drawn_slot_tidy_of_given S hcoins hgiven
  exact prepared_lane_tidy_of_slot S hgen hslot

end LevelledHE.Lib.EfficiencyAlt

end
