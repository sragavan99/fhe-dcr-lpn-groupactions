module

public import LevelledHE.Lib.EfficiencyAlt.LaneMachineSlots

/-! The input invariant for the slot chain and a bound on the lane's final residue. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability

/-- The conditions on each layer extracted from a successful KeyGen run and an Eval node. -/
structure LaneSupported (S : LevelledSetup) (a : LaneInput) : Prop where
  /-- The setup tests for the layer's security parameter pass. -/
  tests : S.Tests a.lam
  /-- A positive boundary modulus keeps every squaring state within a polynomial bound. -/
  modulus_pos : 0 < a.modulus
  /-- The transition list contains one entry per generated layer. -/
  transitions_length : a.transitions.length = a.levels
  /-- Every transition entry has the slot machine's required shapes. -/
  transitions_wellFormed : ∀ d ∈ a.transitions, d.WellFormed (S.tp a.lam)
  /-- Each transition's target is the next transition's source. -/
  transitions_chain : ∀ i, i + 1 < a.levels →
    (a.transitions.getD i default).N' = (a.transitions.getD (i + 1) default).N
  /-- The encrypted key bits are valid residues for the first transition. -/
  keyBits_below : ∀ c ∈ a.keyBits, c < (a.transitions.getD 0 default).N ^ 2

/-- Every slot result is a residue below the target modulus squared. -/
theorem lane_slot_output_lt {π : TransitionParams} (key : TransitionPublic π)
    (gate : SlotGate) (coins : SlotCoins π) (h : 0 < key.N') :
    slotOutput key gate coins < key.N' ^ 2 := by
  let : NeZero (key.N' ^ 2) := ⟨(Nat.pow_pos h).ne'⟩
  exact ZMod.val_lt _

private theorem lane_runSlots_output_lt {π : TransitionParams} (keys : ℕ → TransitionPublic π)
    (C : LeveledCircuit) (inputs : List ℕ) (coins : ℕ → ℕ → SlotCoins π) (n : ℕ)
    (h : 0 < (keys n).N') :
    (runSlots keys C inputs coins (n + 1)).getD 0 0 < (keys n).N' ^ 2 := by
  rw [runSlots]
  cases C.layers.getD n [] with
  | nil => simpa using Nat.pow_pos (n := 2) h
  | cons gate rest =>
    simp only [List.mapIdx_cons, List.getD_cons_zero]
    exact lane_slot_output_lt _ _ _ h

/-- The last transition bounds the supported output even if the circuit has an empty last row. -/
theorem prepared_lane_output_lt (S : LevelledSetup) (a : LaneInput)
    (hlevels : 0 < a.levels)
    (hmod : 0 < (a.transitions.getD (a.levels - 1) default).N')
    {c : ℕ} (hc : c ∈ (ProbComp.eval (preparedLane S a)).support) :
    c < (a.transitions.getD (a.levels - 1) default).N' ^ 2 := by
  cases hn : a.levels with
  | zero => simp [hn] at hlevels
  | succ n =>
    rw [hn, Nat.add_sub_cancel] at hmod
    simp only [Nat.add_sub_cancel]
    unfold preparedLane laneRun at hc
    simp only [LevelledHE.Lib.Efficiency.drawRun_bind, LevelledHE.Lib.Efficiency.drawRun_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hc
    obtain ⟨selected, -, coins, -, rfl⟩ := hc
    rw [hn]
    exact lane_runSlots_output_lt _ _ _ _ n hmod

end LevelledHE.Lib.EfficiencyAlt

end
