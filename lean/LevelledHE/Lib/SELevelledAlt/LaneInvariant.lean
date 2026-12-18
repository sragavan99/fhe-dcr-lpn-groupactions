module

public import LevelledHE.Lib.SELevelledAlt.LaneSchedule
public import LevelledHE.Lib.SELevelledAlt.LaneDerived
import LevelledHE.Lib.SEPairs.Parameters
import CslibFrontier.Languages.Probabilistic.Iteration

@[expose] public section

namespace LevelledHE.Lib.SELevelledAlt

open Cslib Cslib.Probability

/-- The remaining actions align with the key rows. Every accumulated pair is
canonical at the common modulus, including pairs produced by invalid key rows. -/
structure LaneStateReady (s : LaneState) : Prop where
  tests : SE.SetupTests s.lam
  modulus : SE.IsKeyModulus (SE.params s.lam).toTransitionParams s.N
  rowLength : ∀ row ∈ s.keys, row.length = (SE.params s.lam).J
  actionsMatch : EfficiencyAlt.LaneActionsMatch s.actions (s.keys.map fun _ => default)
  belowRange : ∀ c ∈ s.below, SE.PairInRange s.N c
  doneRange : ∀ c ∈ s.doneRev, SE.PairInRange s.N c

private theorem laneStateInitial_actions (lam N n : ℕ) (keys : List (List SE.Pair))
    (rows : List (List LevelGate)) (below : List SE.Pair) (h : keys.length = n) :
    EfficiencyAlt.LaneActionsMatch (laneStateInitial lam N keys rows below n).actions
      ((laneStateInitial lam N keys rows below n).keys.map fun _ => default) := by
  subst n
  simpa only [laneStateInitial, List.length_map] using
    EfficiencyAlt.lane_slot_actions_match rows (keys.map (fun _ => (default : TransitionData)))

private theorem laneStateInitial_ready_of {lam N n : ℕ} {keys : List (List SE.Pair)}
    {below : List SE.Pair} (rows : List (List LevelGate)) (ht : SE.SetupTests lam)
    (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams N)
    (hrows : ∀ row ∈ keys, row.length = (SE.params lam).J)
    (hbelow : ∀ c ∈ below, SE.PairInRange N c) (hn : keys.length = n) :
    LaneStateReady (laneStateInitial lam N keys rows below n) := by
  exact ⟨ht, hN, hrows, laneStateInitial_actions lam N n keys rows below hn, hbelow,
    fun c hc => (List.not_mem_nil (a := c) hc).elim⟩

theorem laneStateInitial_ready {a : SE.LaneInput} (ha : a ∈ SE.LaneInvocationSupported)
    (C : LeveledCircuit) :
    LaneStateReady (laneStateInitial a.lam a.N a.tables.tail C.layers (laneDerivedInputs a)
      (SE.params a.lam).Gamma) := by
  obtain ⟨ht, hN, hlen, hrows, _, _⟩ := ha
  have hg : a.tables.tail.length = (SE.params a.lam).Gamma := by
    rw [List.length_tail, hlen, Nat.add_sub_cancel]
  exact laneStateInitial_ready_of C.layers ht hN (fun row hr => (hrows row (List.mem_of_mem_tail hr)).1)
    (fun _ hc => laneDerivedInputs_range (SEPairs.keyModulus_pos hN) hc) hg

theorem LaneStateReady.keys_ne_nil {s : LaneState} (hs : LaneStateReady s) {action rest}
    (ha : s.actions = action :: rest) : s.keys ≠ [] := by
  intro hk
  have hm := hs.actionsMatch
  rw [ha, hk, List.map_nil] at hm
  cases action <;> exact hm

theorem laneState_slotSupported {s : LaneState} (hs : LaneStateReady s) {g rest}
    (ha : s.actions = some g :: rest) :
    SE.SlotDrawnSupported ⟨s.lam, laneSlotTable s.N (s.keys.getD 0 []), SE.slotOfGate s.below g⟩ := by
  have hN : 1 < s.N := by
    have ht := hs.tests.t_ge
    exact (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : 2 * (SE.params s.lam).t - 2 ≠ 0)).trans_le
      hs.modulus.2.1
  have hpos : 0 < s.N ^ 2 := pow_pos (by omega) _
  have hrow : s.keys.getD 0 [] ∈ s.keys := by
    cases hk : s.keys with
    | nil => exact (hs.keys_ne_nil ha hk).elim
    | cons key keys => simp only [List.getD_cons_zero, List.mem_cons, true_or]
  have hoperand (i : ℕ) : SE.PairInRange s.N (s.below.getD i (1, 1)) := by
    by_cases hi : i < s.below.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hs.belowRange _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      exact ⟨one_lt_pow₀ hN (by decide : 2 ≠ 0), one_lt_pow₀ hN (by decide : 2 ≠ 0)⟩
  refine ⟨hs.tests, hs.modulus, by simpa only [laneSlotTable, List.length_map] using hs.rowLength _ hrow,
    ?_, ?_⟩
  · intro c hc
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨Nat.mod_lt _ hpos, Nat.mod_lt _ hpos⟩
  · cases g
    · exact ⟨hoperand _, hoperand _⟩
    · exact hoperand _
    · trivial

theorem laneState_step_ready {s b : LaneState} (hs : LaneStateReady s)
    (hb : b ∈ (laneStateStep s).eval.support) : LaneStateReady b := by
  cases ha : s.actions with
  | nil =>
    rw [laneStateStep, ha, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
    exact hb ▸ hs
  | cons action rest =>
    have hm := hs.actionsMatch
    rw [ha] at hm
    cases action with
    | none =>
      rw [laneStateStep, ha, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
      subst b
      refine ⟨hs.tests, hs.modulus, fun row hr => hs.rowLength row (List.mem_of_mem_tail hr), ?_,
        fun c hc => hs.doneRange c (List.mem_reverse.mp hc), ?_⟩
      · cases hk : s.keys with
        | nil => exact (hs.keys_ne_nil ha hk).elim
        | cons key keys =>
          simpa only [laneStateCommit, hk, List.map_cons, List.tail_cons, EfficiencyAlt.LaneActionsMatch] using hm
      · simp only [laneStateCommit, List.not_mem_nil, false_implies, implies_true]
    | some g =>
      rw [laneStateStep, ha, ProbComp.eval_map, PMF.mem_support_map_iff] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      refine ⟨hs.tests, hs.modulus, hs.rowLength, ?_, hs.belowRange, ?_⟩
      · cases hk : s.keys with
        | nil => exact (hs.keys_ne_nil ha hk).elim
        | cons key keys =>
          simpa only [laneStateStore, hk, List.map_cons, EfficiencyAlt.LaneActionsMatch] using hm
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact laneDrawSlot_range (SEPairs.keyModulus_pos hs.modulus) hc
        · exact hs.doneRange _ hd

theorem laneState_prefix_ready {a : LaneState} (ha : LaneStateReady a) (i : ℕ) {b : LaneState}
    (hb : b ∈ (ProbComp.eval (OracleComp.iterate i laneStateStep a)).support) : LaneStateReady b :=
  ProbComp.iterate_invariant i laneStateStep a (fun _ s => LaneStateReady s) ha
    (fun _ _ _ hs _ hb => laneState_step_ready hs hb) b hb

end LevelledHE.Lib.SELevelledAlt

end
