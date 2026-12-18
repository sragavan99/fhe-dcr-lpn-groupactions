module

public import LevelledHE.Lib.SELevelledAlt.LaneInvariant
public import LevelledHE.Lib.SEInfraAlt.SlotDrawn
public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly

@[expose] public section

namespace LevelledHE.Lib.SELevelledAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime Polynomial
open EfficiencyAlt (TidyTimedOn LaneSlotAction encLaneSlotAction)

private def laneHead (s : LaneState) : LaneSlotAction := s.actions.headD none

private def laneHasGate (s : LaneState) : Bool := (laneHead s).isSome

private def laneNoGate (s : LaneState) : LaneState :=
  if s.actions.isEmpty then s else laneStateCommit s s.actions.tail

private def laneSlotArgs (s : LaneState) : SE.SlotInput :=
  ⟨s.lam, laneSlotTable s.N (s.keys.getD 0 []),
    SE.slotOfGate s.below ((laneHead s).getD (.const false))⟩

private noncomputable def laneWithGate (s : LaneState) : ProbComp LaneState :=
  (fun out => laneStateStore s s.actions.tail out.2) <$> SE.slotDrawn (laneSlotArgs s)

private theorem laneHead_polyTime : ComputableInPolyTime laneHead encLaneState encLaneSlotAction :=
  listHeadDWithInput (encLaneState_actions_polyTime id') (const none)

private theorem laneHasGate_polyTime : ComputableInPolyTime laneHasGate encLaneState encBool :=
  optionIsSome laneHead_polyTime

private theorem laneNoGate_polyTime : ComputableInPolyTime laneNoGate encLaneState encLaneState := by
  have ha := encLaneState_actions_polyTime id'
  have hk := encLaneState_keys_polyTime id'
  have hd := encLaneState_doneRev_polyTime id'
  exact ite ((listIsEmpty' encLaneSlotAction).comp ha) id'
    (encLaneState_mk_polyTime (encLaneState_lam_polyTime id') (encLaneState_N_polyTime id')
      ((listTail (encList SE.encSEPair)).comp hk) ((listTail encLaneSlotAction).comp ha)
      ((listReverse SE.encSEPair).comp hd) (const []))

private theorem normalizedTable_polyTime :
    ComputableInPolyTime (fun a : ℕ × List SE.Pair => laneSlotTable a.1 a.2)
      (encProd encNat (encList SE.encSEPair)) SE.encSETransitionData := by
  have hn := fst encNat SE.encSEPair
  have hc := snd encNat SE.encSEPair
  have hm := binary_mul' hn hn
  have hnorm : ComputableInPolyTime (fun a : ℕ × SE.Pair => SE.canonicalPair a.1 a.2)
      (encProd encNat SE.encSEPair) SE.encSEPair :=
    ((binary_mod' hc.fst' hm).prod (binary_mod' hc.snd' hm)).of_enc_eq fun a => by
      simp only [SE.canonicalPair, pow_two]
  have hN := fst encNat (encList SE.encSEPair)
  exact SE.encSETransitionData_mk_polyTime hN (mapWith hnorm hN (snd encNat (encList SE.encSEPair)))

private theorem gateToSlot_polyTime :
    ComputableInPolyTime (fun a : List SE.Pair × LevelGate => SE.slotOfGate a.1 a.2)
      (encProd (encList SE.encSEPair) encLevelGate) SE.encSESlotGate := by
  let e := encList SE.encSEPair
  have hn := fst e (encProd encNat encNat)
  have hi := snd e (encProd encNat encNat)
  have hNand := SE.encSESlotGate_nand_polyTime (listGetD_binary (1, 1) hn hi.fst')
    (listGetD_binary (1, 1) hn hi.snd')
  have hId := SE.encSESlotGate_id_polyTime (listGetD_binary (1, 1) (fst e encNat) (snd e encNat))
  have hConst := SE.encSESlotGate_const_polyTime (snd e encBool)
  exact (encLevelGate_elim_polyTime hNand hId hConst).of_enc_eq (fun a => by cases a.2 <;> rfl)

private theorem laneSlotArgs_polyTime : ComputableInPolyTime laneSlotArgs encLaneState SE.encSESlotInput := by
  have ht := listGetDWithInput (encLaneState_keys_polyTime id') (const 0) []
  have hd := normalizedTable_polyTime.comp ((encLaneState_N_polyTime id').prod ht)
  have hg := optionGetDWithInput laneHead_polyTime (const (.const false))
  have hb := encLaneState_below_polyTime id'
  exact SE.encSESlotInput_mk_polyTime (encLaneState_lam_polyTime id') hd (gateToSlot_polyTime.comp (hb.prod hg))

private theorem laneStore_polyTime :
    ComputableInPolyTime (fun a : LaneState × (List ℚ × SE.Pair) => laneStateStore a.1 a.1.actions.tail a.2.2)
      (encProd encLaneState SE.encSESlotOutput) encLaneState := by
  have ha := fst encLaneState SE.encSESlotOutput
  have hc := (snd encLaneState SE.encSESlotOutput).snd'
  exact encLaneState_mk_polyTime (encLaneState_lam_polyTime ha) (encLaneState_N_polyTime ha)
    (encLaneState_keys_polyTime ha) ((listTail encLaneSlotAction).comp (encLaneState_actions_polyTime ha))
    (encLaneState_below_polyTime ha) (cons' hc (encLaneState_doneRev_polyTime ha))

private theorem laneWithGate_tidy :
    ∃ r : Polynomial ℕ, TidyTimedOn encLaneState encLaneState laneWithGate
      (fun _ : Unit => {s | LaneStateReady s ∧ laneHasGate s})
      (fun _ s => r.eval (encLaneState s).length) := by
  let V : Unit → Set LaneState := fun _ => {s | LaneStateReady s ∧ laneHasGate s}
  obtain ⟨_, hslot⟩ := SEInfraAlt.slotDrawn_tidy
  obtain ⟨r, hdraw⟩ := hslot.preprocess_polytime (U := V) laneSlotArgs_polyTime (fun _ s hs => by
    obtain ⟨hs, hg⟩ := hs
    cases ha : s.actions with
    | nil => simp [laneHasGate, laneHead, ha] at hg
    | cons action rest =>
      cases action with
      | none => simp [laneHasGate, laneHead, ha] at hg
      | some g =>
        simpa only [laneSlotArgs, laneHead, ha, List.headD_cons, Option.getD_some, Function.comp_apply,
          Set.mem_ofPred_eq]
          using laneState_slotSupported hs ha)
  obtain ⟨k, hkeep⟩ := hdraw.pair (id' (encIn := encLaneState))
  have hkeep' : TidyTimedOn encLaneState (encProd encLaneState SE.encSESlotOutput)
      (fun s => (fun out => (s, out)) <$> SE.slotDrawn (laneSlotArgs s)) V
      (fun _ s => (k + r).eval (encLaneState s).length) := by
    simpa only [eval_add, Function.comp_apply] using hkeep
  obtain ⟨w, hw⟩ := hkeep'.map_polytime laneStore_polyTime
  exact ⟨w, hw.congr fun s => by simp only [laneWithGate, Functor.map_map]⟩

/-- The ready state allows each scheduled gate to call the clean drawn slot
with its exact two-component operands. Row commits use a deterministic phase. -/
theorem laneStateStep_tidy :
    ∃ r : Polynomial ℕ, TidyTimedOn encLaneState encLaneState laneStateStep
      (fun _ : Unit => {s | LaneStateReady s}) (fun _ s => r.eval (encLaneState s).length) := by
  obtain ⟨_, hy⟩ := laneWithGate_tidy
  obtain ⟨_, hn⟩ := TidyTimedOn.of_polyTime (U := fun _ : Unit => Set.univ) laneNoGate_polyTime
  obtain ⟨r, h⟩ := TidyTimedOn.cond_polynomial laneHasGate_polyTime hy hn
    (U := fun _ : Unit => {s | LaneStateReady s}) (fun _ s hs => by
      cases hh : laneHasGate s <;> simp_all)
  refine ⟨r, h.congr fun s => ?_⟩
  cases ha : s.actions with
  | nil => simp [laneStateStep, laneHasGate, laneHead, laneNoGate, ha]
  | cons action rest =>
    cases action <;> simp [laneStateStep, laneHasGate, laneHead, laneNoGate, laneWithGate,
      laneSlotArgs, laneDrawSlot, ha, Functor.map_map]

end LevelledHE.Lib.SELevelledAlt

end
