module

public import LevelledHE.Lib.SELevelledAlt.LaneInvariant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.EncLen

@[expose] public section

namespace LevelledHE.Lib.SELevelledAlt

open Cslib Cslib.Encoding Cslib.Probability Polynomial Turing.MultiTapeTM
open EfficiencyAlt (encLaneSlotAction)

private def stateCells (s : LaneState) : ℕ := s.below.length + s.doneRev.length + s.actions.length

private theorem stateCells_le (s : LaneState) : stateCells s ≤ (encLaneState s).length := by
  have hb := length_le_length_encList SE.encSEPair s.below
  have hd := length_le_length_encList SE.encSEPair s.doneRev
  have ha := length_le_length_encList encLaneSlotAction s.actions
  enc_len [stateCells, encLaneState_apply]

private structure LanePrefix (initial s : LaneState) : Prop where
  lam_eq : s.lam = initial.lam
  modulus_eq : s.N = initial.N
  keys : s.keys.Sublist initial.keys
  actions : s.actions.Sublist initial.actions
  cells : stateCells s ≤ stateCells initial

private theorem LanePrefix.step {initial s b : LaneState} (h : LanePrefix initial s)
    (hb : b ∈ (laneStateStep s).eval.support) : LanePrefix initial b := by
  cases ha : s.actions with
  | nil =>
    rw [laneStateStep, ha, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
    exact hb ▸ h
  | cons action rest =>
    have hrest : rest.Sublist initial.actions :=
      (by simpa only [ha, List.tail_cons] using List.tail_sublist s.actions : rest.Sublist s.actions).trans
        h.actions
    cases action with
    | none =>
      rw [laneStateStep, ha, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
      subst b
      refine ⟨h.lam_eq, h.modulus_eq, (List.tail_sublist _).trans h.keys, hrest, le_trans ?_ h.cells⟩
      simp only [stateCells, laneStateCommit, List.length_reverse, List.length_nil, ha, List.length_cons]
      omega
    | some g =>
      rw [laneStateStep, ha, ProbComp.eval_map, PMF.mem_support_map_iff] at hb
      obtain ⟨c, _, rfl⟩ := hb
      refine ⟨h.lam_eq, h.modulus_eq, h.keys, hrest, le_trans ?_ h.cells⟩
      simp only [stateCells, laneStateStore, List.length_cons, ha]
      omega

/-- The keys and scheduled actions are consumed from the front. Every slot
adds at most one bounded pair, so the two row registers and remaining actions
fit the same polynomial throughout the loop, as in Part I's prefix bound. -/
theorem laneState_prefix_length :
    ∃ p : Polynomial ℕ, ∀ a : LaneState, LaneStateReady a → ∀ i : ℕ,
      ∀ b ∈ (ProbComp.eval (OracleComp.iterate i laneStateStep a)).support,
        (encLaneState b).length ≤ p.eval (encLaneState a).length := by
  let p : Polynomial ℕ := 2 * (4 * X + X * (12 * X + 3)) + 6
  refine ⟨p, ?_⟩
  intro a ha i b hb
  have h := ProbComp.iterate_invariant i laneStateStep a (fun _ s => LanePrefix a s)
    ⟨rfl, rfl, List.Sublist.refl _, List.Sublist.refl _, le_rfl⟩
    (fun _ _ _ hs _ hb => LanePrefix.step hs hb) b hb
  have hs := laneState_prefix_ready ha i hb
  let n := (encLaneState a).length
  have hlam : (encUnary b.lam).length ≤ n := by rw [h.lam_eq]; enc_len [n, encLaneState_apply]
  have hn : (encNat b.N).length ≤ n := by rw [h.modulus_eq]; enc_len [n, encLaneState_apply]
  have hkeys : (SE.encPairLists b.keys).length ≤ n :=
    (length_encList_sublist _ h.keys).trans (by
      change (SE.encPairLists a.keys).length ≤ n
      enc_len [n, encLaneState_apply])
  have hactions : (encList encLaneSlotAction b.actions).length ≤ n :=
    (length_encList_sublist _ h.actions).trans (by enc_len [n, encLaneState_apply])
  have hpair (c : SE.Pair) (hc : SE.PairInRange b.N c) : (SE.encSEPair c).length ≤ 6 * n + 1 := by
    have hmul := length_encNat_mul_le b.N b.N
    rw [← pow_two] at hmul
    have h₁ := (length_encNat_mono hc.1.le).trans hmul
    have h₂ := (length_encNat_mono hc.2.le).trans hmul
    simp only [SE.encSEPair, length_encProd]
    omega
  have hbelow := length_encList_le SE.encSEPair b.below (fun c hc => hpair c (hs.belowRange c hc))
  have hdone := length_encList_le SE.encSEPair b.doneRev (fun c hc => hpair c (hs.doneRange c hc))
  have hcells : b.below.length + b.doneRev.length ≤ n :=
    (Nat.le_add_right _ b.actions.length).trans (h.cells.trans (stateCells_le a))
  have hrows : (encList SE.encSEPair b.below).length + (encList SE.encSEPair b.doneRev).length ≤
      n * (12 * n + 3) := by
    have hh := (Nat.add_le_add hbelow hdone).trans
      (Nat.add_mul _ _ _ ▸ Nat.mul_le_mul_right (2 * (6 * n + 1) + 1) hcells)
    simpa only [Nat.mul_add, ← Nat.mul_assoc, show 2 * 6 = 12 from rfl,
      show 2 * 1 + 1 = 3 from rfl, Nat.add_assoc] using hh
  change (encLaneState b).length ≤ p.eval n
  simp only [p, eval_add, eval_mul, eval_ofNat, eval_X]
  enc_len [encLaneState_apply] at hlam ⊢

end LevelledHE.Lib.SELevelledAlt

end
