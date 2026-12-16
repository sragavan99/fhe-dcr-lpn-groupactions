module

public import LevelledHE.Lib.EfficiencyAlt.LaneMachineSchedule
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineSupport
import LevelledHE.Lib.Lanes.KeyEncryption
import LevelledHE.Sanity.SlotCost

/-! The slot-chain invariant, preserved by each supported action. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Turing.MultiTapeTM

/-- Each action which commits a row consumes one transition, while a gate uses the current one. -/
def LaneActionsMatch : List LaneSlotAction → List TransitionData → Prop
  | [], keys => keys = []
  | none :: rest, _ :: keys => LaneActionsMatch rest keys
  | some _ :: rest, key :: keys => LaneActionsMatch rest (key :: keys)
  | _ :: _, [] => False

private theorem lane_actions_match_cons_row (gates : List LevelGate)
    (actions : List LaneSlotAction) (key : TransitionData) (keys : List TransitionData)
    (h : LaneActionsMatch actions keys) :
    LaneActionsMatch (gates.map some ++ none :: actions) (key :: keys) := by
  induction gates with
  | nil => exact h
  | cons _ _ ih => exact ih

/-- The scheduled commit markers correspond to the successive transition keys. -/
theorem lane_slot_actions_match (rows : List (List LevelGate)) (keys : List TransitionData) :
    LaneActionsMatch (laneSlotActions keys.length rows) keys := by
  induction keys generalizing rows with
  | nil => rfl
  | cons key keys ih =>
    rw [List.length_cons, lane_slot_actions_succ]
    exact lane_actions_match_cons_row _ _ _ _ (ih rows.tail)

/-- The keys and ciphertext registers justify calling the drawn-slot machine at the next gate. -/
structure LaneSlotReady (S : LevelledSetup) (s : LaneSlotState) : Prop where
  /-- The parameter table is on its ordinary branch. -/
  tests : S.Tests s.lam
  /-- Every remaining key satisfies the frozen input-shape promise. -/
  keys_wellFormed : ∀ d ∈ s.keys, d.WellFormed (S.tp s.lam)
  /-- The target modulus of one key is the source modulus of the next. -/
  key_chain : s.keys.IsChain (fun a b => a.N' = b.N)
  /-- Actions advance through exactly the remaining keys. -/
  actions_match : LaneActionsMatch s.actions s.keys
  /-- The previous row is in the first remaining key's source ring. -/
  below_lt : s.keys ≠ [] → ∀ c ∈ s.below, c < (s.keys.headD default).N ^ 2
  /-- The accumulated row is in the first remaining key's target ring. -/
  done_lt : s.keys ≠ [] → ∀ c ∈ s.doneRev, c < (s.keys.headD default).N' ^ 2

private theorem lane_key_chain_of_getD (keys : List TransitionData)
    (h : ∀ i, i + 1 < keys.length →
      (keys.getD i default).N' = (keys.getD (i + 1) default).N) :
    keys.IsChain (fun a b => a.N' = b.N) := by
  induction keys with
  | nil => exact List.isChain_nil
  | cons key keys ih =>
    have ht := ih fun i hi => by
      simpa only [List.getD_cons_succ] using h (i + 1) (by simp only [List.length_cons]; omega)
    rw [List.isChain_cons]
    refine ⟨fun d hd => ?_, ht⟩
    cases keys with
    | nil => simp at hd
    | cons d₀ keys =>
      have hd' : d₀ = d := by simpa using hd
      subst d
      exact h 0 (by simp)

theorem lane_slot_initial_ready (S : LevelledSetup) (a : LaneInput)
    (C : LeveledCircuit) (ha : LaneSupported S a) :
    LaneSlotReady S (laneSlotInitial a.lam a.transitions C.layers a.keyBits a.levels) := by
  refine ⟨ha.tests, ha.transitions_wellFormed, lane_key_chain_of_getD _ (fun i hi => ?_), ?_, ?_, ?_⟩
  · exact ha.transitions_chain i (ha.transitions_length ▸ hi)
  · change LaneActionsMatch (laneSlotActions a.levels C.layers) a.transitions
    rw [← ha.transitions_length]
    exact lane_slot_actions_match _ _
  · simpa only [laneSlotInitial, List.headD_eq_getD] using fun (_ : a.transitions ≠ []) =>
      ha.keyBits_below
  · simp [laneSlotInitial]

theorem lane_slot_ready_query (S : LevelledSetup) (s : LaneSlotState)
    (g : LevelGate) (rest : List LaneSlotAction)
    (hs : LaneSlotReady S s) (hg : s.actions = some g :: rest) :
    (s.lam, s.keys.headD default, g.toSlot s.below) ∈ S.SlotDrawnSupported () := by
  cases hk : s.keys with
  | nil =>
    have h := hs.actions_match
    rw [hg, hk] at h
    exact False.elim h
  | cons d keys =>
    have hd := hs.keys_wellFormed d (by simp [hk])
    have hN := Lanes.modulus_pos hd.1
    have hget (i : ℕ) : s.below.getD i 0 < d.N ^ 2 := by
      by_cases hi : i < s.below.length
      · simpa only [hk, List.headD_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some] using
          hs.below_lt (by simp [hk]) s.below[i] (List.getElem_mem hi)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi)]
        exact Nat.pow_pos hN
    change S.Tests s.lam ∧ d.WellFormed (S.tp s.lam) ∧
      LevelledSetup.SlotGate.OperandsBelow d.N (g.toSlot s.below)
    refine ⟨hs.tests, hd, ?_⟩
    cases g with
    | nand i j => exact ⟨hget i, hget j⟩
    | id i => exact hget i
    | const b => trivial

/-- Every possible drawn slot output is below the current key's target squared. -/
theorem lane_slot_drawn_lt (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (gate : SlotGate) (h : 0 < d.N') {c : ℕ} (hc : c ∈ (S.slotDrawn (lam, d, gate)).eval.support) :
    c < d.N' ^ 2 := by
  rw [Sanity.SlotCost.slotDrawn_eq_lane, LevelledHE.Lib.Efficiency.drawRun_bind] at hc
  simp only [LevelledHE.Lib.Efficiency.drawRun_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hc
  obtain ⟨coins, -, rfl⟩ := hc
  exact lane_slot_output_lt _ gate coins h

theorem lane_slot_ready_store (S : LevelledSetup) (s : LaneSlotState)
    (g : LevelGate) (rest : List LaneSlotAction)
    (hs : LaneSlotReady S s) (hg : s.actions = some g :: rest)
    {c : ℕ} (hc : c ∈ (S.slotDrawn (s.lam, s.keys.headD default, g.toSlot s.below)).eval.support) :
    LaneSlotReady S (laneSlotStore s rest c) ∧ c < (s.keys.headD default).N' ^ 2 := by
  have hmatch := hs.actions_match
  rw [hg] at hmatch
  cases hk : s.keys with
  | nil => rw [hk] at hmatch; exact False.elim hmatch
  | cons d keys =>
    have hd := hs.keys_wellFormed d (by simp [hk])
    have hout := lane_slot_drawn_lt S s.lam (s.keys.headD default) (g.toSlot s.below)
      (by simpa only [hk, List.headD_cons] using Lanes.modulus_pos hd.2.1) hc
    refine ⟨⟨hs.tests, hs.keys_wellFormed, hs.key_chain, ?_, hs.below_lt, ?_⟩, by simpa only [hk] using hout⟩
    · simpa only [laneSlotStore, hk, LaneActionsMatch] using hmatch
    · intro hne z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hout
      · exact hs.done_lt hne z hz

theorem lane_slot_ready_commit (S : LevelledSetup) (s : LaneSlotState)
    (rest : List LaneSlotAction) (hs : LaneSlotReady S s) (ha : s.actions = none :: rest) :
    LaneSlotReady S (laneSlotCommit s rest) := by
  have hmatch := hs.actions_match
  have hchain := hs.key_chain
  rw [ha] at hmatch
  cases hk : s.keys with
  | nil => rw [hk] at hmatch; exact False.elim hmatch
  | cons d keys =>
    rw [hk, List.isChain_cons] at hchain
    refine ⟨hs.tests, ?_, by simpa only [laneSlotCommit, hk, List.tail_cons] using hchain.2,
      ?_, ?_, by simp [laneSlotCommit]⟩
    · intro k hmem
      exact hs.keys_wellFormed k (List.mem_of_mem_tail hmem)
    · simpa only [laneSlotCommit, hk, List.tail_cons, LaneActionsMatch] using hmatch
    · intro hne z hz
      have hlt := hs.done_lt (by simp [hk]) z (List.mem_reverse.mp hz)
      have hn : keys ≠ [] := by simpa only [laneSlotCommit, hk, List.tail_cons] using hne
      have hkey := hchain.1 (keys.headD default) (by cases keys <;> simp_all)
      simpa only [laneSlotCommit, hk, List.tail_cons, List.headD_cons, hkey] using hlt

end LevelledHE.Lib.EfficiencyAlt

end
