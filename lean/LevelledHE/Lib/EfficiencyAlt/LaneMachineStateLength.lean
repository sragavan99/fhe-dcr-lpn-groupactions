module

public import LevelledHE.Lib.EfficiencyAlt.LaneMachineInvariant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Tactic.EncLen

/-! The lane's slot loop retains bounded state throughout its supported executions. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Encoding Cslib.Probability Turing.MultiTapeTM Polynomial

private def laneSlotCells (s : LaneSlotState) : ℕ :=
  s.below.length + s.doneRev.length + s.actions.length

private theorem lane_slot_fields_le (s : LaneSlotState) :
    (encUnary s.lam).length ≤ (encLaneSlotState s).length ∧
    (encList encTransitionData s.keys).length ≤ (encLaneSlotState s).length ∧
    (encList encLaneSlotAction s.actions).length ≤ (encLaneSlotState s).length ∧
    (encList encNat s.below).length ≤ (encLaneSlotState s).length ∧
    (encList encNat s.doneRev).length ≤ (encLaneSlotState s).length := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> enc_len [encLaneSlotState_apply]

private theorem lane_slot_cells_le (s : LaneSlotState) :
    laneSlotCells s ≤ (encLaneSlotState s).length := by
  have hb := length_le_length_encList encNat s.below
  have hd := length_le_length_encList encNat s.doneRev
  have ha := length_le_length_encList encLaneSlotAction s.actions
  enc_len [laneSlotCells, encLaneSlotState_apply]

private theorem lane_slot_ciphertext_bits (initial : LaneSlotState) {key : TransitionData}
    (hk : key ∈ initial.keys) {c : ℕ} (hc : c < key.N' ^ 2) :
    (encNat c).length ≤ 2 * (encLaneSlotState initial).length := by
  have hkey : (encNat key.N').length ≤ (encTransitionData key).length := by
    enc_len [encTransitionData_apply]
  have hk' := length_le_encList_of_mem encTransitionData hk
  have hbound := hkey.trans (hk'.trans (lane_slot_fields_le initial).2.1)
  have hmul := length_encNat_mul_le key.N' key.N'
  rw [← pow_two] at hmul
  exact (length_encNat_mono hc.le).trans (hmul.trans (by omega))

private structure LaneSlotLengthInvariant (S : LevelledSetup) (initial s : LaneSlotState) :
    Prop where
  ready : LaneSlotReady S s
  lam_eq : s.lam = initial.lam
  keys_sublist : s.keys.Sublist initial.keys
  actions_sublist : s.actions.Sublist initial.actions
  cells_le : laneSlotCells s ≤ laneSlotCells initial
  entries_le : ∀ c, c ∈ s.below ∨ c ∈ s.doneRev →
    (encNat c).length ≤ 2 * (encLaneSlotState initial).length

private theorem lane_slot_length_initial (S : LevelledSetup) (initial : LaneSlotState)
    (h : LaneSlotReady S initial) : LaneSlotLengthInvariant S initial initial := by
  refine ⟨h, rfl, List.Sublist.refl _, List.Sublist.refl _, le_rfl, ?_⟩
  intro c hc
  rcases hc with hc | hc
  · exact (length_le_encList_of_mem encNat hc).trans
      ((lane_slot_fields_le initial).2.2.2.1.trans (by omega))
  · exact (length_le_encList_of_mem encNat hc).trans
      ((lane_slot_fields_le initial).2.2.2.2.trans (by omega))

private theorem lane_slot_length_step (S : LevelledSetup) {initial s : LaneSlotState}
    (h : LaneSlotLengthInvariant S initial s) {next : LaneSlotState}
    (hn : next ∈ (ProbComp.eval (laneSlotStep S s)).support) :
    LaneSlotLengthInvariant S initial next := by
  cases ha : s.actions with
  | nil =>
    rw [laneSlotStep, ha, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hn
    subst next
    exact h
  | cons act rest =>
    have hrest : rest.Sublist s.actions := by
      simpa only [ha, List.tail_cons] using List.tail_sublist s.actions
    cases act with
    | none =>
      rw [laneSlotStep, ha, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hn
      subst next
      have hc : laneSlotCells (laneSlotCommit s rest) ≤ laneSlotCells s := by
        simp only [laneSlotCells, laneSlotCommit, List.length_reverse, List.length_nil, ha,
          List.length_cons]
        omega
      refine ⟨lane_slot_ready_commit S s rest h.ready ha, h.lam_eq,
        (List.tail_sublist _).trans h.keys_sublist, hrest.trans h.actions_sublist,
        hc.trans h.cells_le, ?_⟩
      intro c hc'
      exact h.entries_le c (.inr (by simpa only [laneSlotCommit, List.mem_reverse, List.not_mem_nil,
        or_false] using hc'))
    | some g =>
      rw [laneSlotStep, ha, ProbComp.eval_map, PMF.mem_support_map_iff] at hn
      obtain ⟨c, hc, rfl⟩ := hn
      obtain ⟨hready, hlt⟩ := lane_slot_ready_store S s g rest h.ready ha hc
      have hkey : s.keys.headD default ∈ s.keys := by
        cases hk : s.keys with
        | nil =>
          have hm := h.ready.actions_match
          rw [ha, hk] at hm
          exact hm.elim
        | cons key keys => simp
      have hcount : laneSlotCells (laneSlotStore s rest c) = laneSlotCells s := by
        simp only [laneSlotCells, laneSlotStore, List.length_cons, ha]
        omega
      refine ⟨hready, h.lam_eq, h.keys_sublist, hrest.trans h.actions_sublist,
        hcount.le.trans h.cells_le, ?_⟩
      intro x hx
      rcases hx with hx | hx
      · exact h.entries_le x (.inl hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact lane_slot_ciphertext_bits initial (h.keys_sublist.subset hkey) hlt
        · exact h.entries_le x (.inr hx)

/-- A single polynomial bounds the encoding of every supported slot-loop prefix state in terms
of its initial encoding. -/
theorem lane_slot_prefix_length (S : LevelledSetup) :
    ∃ p : Polynomial ℕ, ∀ a : LaneSlotState, LaneSlotReady S a → ∀ i ≤ a.actions.length,
      ∀ b ∈ (ProbComp.eval (OracleComp.iterate i (laneSlotStep S) a)).support,
        (encLaneSlotState b).length ≤ p.eval (encLaneSlotState a).length := by
  let p : Polynomial ℕ := 2 * (3 * X + X * (4 * X + 1)) + 4
  refine ⟨p, ?_⟩
  intro a ha i _ b hb
  have h := ProbComp.iterate_invariant i (laneSlotStep S) a
    (fun _ s => LaneSlotLengthInvariant S a s) (lane_slot_length_initial S a ha)
    (fun _ _ _ hs _ ht => lane_slot_length_step S hs ht) b hb
  let n := (encLaneSlotState a).length
  have hfields := lane_slot_fields_le a
  have hlam : (encUnary b.lam).length ≤ n := h.lam_eq ▸ hfields.1
  have hkeys : (encList encTransitionData b.keys).length ≤ n :=
    (length_encList_sublist _ h.keys_sublist).trans hfields.2.1
  have hactions : (encList encLaneSlotAction b.actions).length ≤ n :=
    (length_encList_sublist _ h.actions_sublist).trans hfields.2.2.1
  have hcells : b.below.length + b.doneRev.length ≤ n :=
    (Nat.le_add_right _ b.actions.length).trans (h.cells_le.trans (lane_slot_cells_le a))
  have hbelow := length_encList_le encNat b.below (b := 2 * n)
    fun c hc => h.entries_le c (.inl hc)
  have hdone := length_encList_le encNat b.doneRev (b := 2 * n)
    fun c hc => h.entries_le c (.inr hc)
  have hrows : (encList encNat b.below).length + (encList encNat b.doneRev).length ≤
      n * (4 * n + 1) := by
    have hsum := (Nat.add_le_add hbelow hdone).trans
      (Nat.add_mul _ _ _ ▸ Nat.mul_le_mul_right (2 * (2 * n) + 1) hcells)
    simpa only [← Nat.mul_assoc, show 2 * 2 = 4 from rfl] using hsum
  change (encLaneSlotState b).length ≤ p.eval n
  simp only [p, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
  enc_len [encLaneSlotState_apply] at hlam ⊢

end LevelledHE.Lib.EfficiencyAlt

end
