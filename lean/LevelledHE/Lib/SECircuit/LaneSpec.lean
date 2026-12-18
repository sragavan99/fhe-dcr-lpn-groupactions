module

public import LevelledHE.Lib.SECircuit.PairDecoder
public import LevelledHE.Lib.SECircuit.AppendixResources
public import LevelledHE.Lib.SECircuit.AppendixEvaluation
public import LevelledHE.Lib.Decoder.Levelize

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib Cslib.Circuits Decoder DecCircuit
open scoped BigOperators

private def voteLeaf (i : Fin 33) : Circuit nandSignature (33 + 2) (6 + 2) :=
  Circuit.wiring nandSignature
    (Fin.addCases (m := 6) (n := 2)
      (fun j : Fin 6 => if j = 0 then Fin.castAdd 2 i else Arith.constWire 33 false)
      (Fin.natAdd 33))

private def voteSum : Circuit nandSignature (33 + 2) (6 + 2) :=
  Circuit.balanced (Arith.paddedAdd (Arith.adder 6)) (Arith.paddedZero 33 6)
    ((List.finRange 33).map voteLeaf)

private theorem voteLeaf_eval (i : Fin 33) (x : Fin 33 → Bool) :
    (voteLeaf i).eval nandInterpretation (withConstants x) =
      Arith.paddedBits 6 (x i).toNat := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro k
    simp only [voteLeaf, Circuit.eval_wiring, Function.comp_apply, Fin.addCases_left,
      Arith.paddedBits, withConstants, Fin.append_left, bitsOf]
    split_ifs with hk
    · subst k
      rw [Fin.append_left]
      cases x i <;> rfl
    · rw [Arith.nand_input_const]
      have hbit : (1 : ℕ).testBit k = false := Bool.eq_false_iff.mpr
        (fun hb => hk (Fin.ext (Nat.testBit_one_eq_true_iff_self_eq_zero.1 hb)))
      cases x i <;> simp [hbit]
  · intro k
    simp [voteLeaf, Arith.paddedBits, withConstants]

private theorem voteSum_size : voteSum.size = 32 * (Arith.adder 6).size := by
  unfold voteSum
  rw [Circuit.size_balanced _ _ (by simp)]
  simp [Function.comp_def, voteLeaf]

private theorem voteSum_depth : voteSum.program.depth ≤ 72 := by
  unfold voteSum
  refine (Arith.program_depth_balanced_le _ _ (d := 0) ?_ ?_).trans ?_
  · intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact Nat.zero_le 0
  · intro _
    exact Nat.zero_le 0
  · have hd : (Arith.adder 6).depth ≤ 12 := Arith.adder_depth_le 6
    have h := Nat.mul_le_mul_right 6 ((Arith.padded_add_depth_le _).trans hd)
    simpa only [List.length_map, List.length_finRange, Nat.zero_add,
      show Nat.clog 2 33 = 6 by decide] using h

private theorem voteSum_eval (x : Fin 33 → Bool) :
    voteSum.eval nandInterpretation (withConstants x) =
      Arith.paddedBits 6 (BitString.weight x) := by
  unfold voteSum withConstants
  rw [Arith.add_tree_eval _ (Arith.adder_eval 6) _ voteLeaf (List.finRange 33) _
    (fun i => (x i).toNat) (Arith.padded_zero_eval _ _ _) (fun i _ => voteLeaf_eval i x)]
  rw [BitString.weight_eq_sum_toNat, ← List.ofFn_eq_map, List.sum_ofFn]

private theorem appendixMajority_eq :
    SE.appendixMajority = (Arith.comparator (6, 17)).comp voteSum := by
  unfold SE.appendixMajority voteSum voteLeaf
  rfl

private theorem appendixMajority_size : SE.appendixMajority.size ≤ 5544 := by
  rw [appendixMajority_eq, Circuit.size_comp, voteSum_size]
  have hA : (Arith.adder 6).size ≤ 168 := Arith.adder_size_le 6
  have hC : (Arith.comparator (6, 17)).size ≤ 168 := Arith.comparator_size_le (6, 17)
  exact Nat.add_le_add (Nat.mul_le_mul_left 32 hA) hC

private theorem appendixMajority_depth : SE.appendixMajority.depth ≤ 84 := by
  rw [appendixMajority_eq, NandCircuit.depth]
  have hC := Arith.comparator_depth_le (6, 17)
  rw [NandCircuit.depth, show 2 * Nat.clog 2 6 + 6 = 12 by decide] at hC
  have hcomp := program_depth_comp_le (Arith.comparator (6, 17)) voteSum
  have hsum := voteSum_depth
  omega

private theorem appendixMajority_eval (x : Fin 33 → Bool) :
    SE.appendixMajority.eval x 0 = majority 33 x := by
  rw [appendixMajority_eq]
  change Circuit.eval ((Arith.comparator (6, 17)).comp voteSum) nandInterpretation
    (withConstants x) 0 = _
  rw [Circuit.eval_comp, voteSum_eval]
  change (Arith.comparator (6, 17)).eval (bitsOf 6 (BitString.weight x)) 0 = _
  exact Arith.comparator_eval 6 17 _ (by decide) (by decide)
    ((BitString.weight_le_length x).trans_lt (by decide))

/-- The concrete comparison of the six-bit vote count with seventeen meets the
Part I bounds and semantics from `majority_of_adder`. -/
theorem appendixMajority_spec :
    SE.appendixMajority.size ≤ 5544 ∧ SE.appendixMajority.depth ≤ 84 ∧
      ∀ x : Fin 33 → Bool, SE.appendixMajority.eval x 0 = majority 33 x :=
  ⟨appendixMajority_size, appendixMajority_depth, appendixMajority_eval⟩

private theorem majorityLane_size_depth {t N : ℕ} (ht : 64 ≤ t) (cs : List (List ℕ)) (o : ℕ) :
    let L := majorityLane SE.appendixMajority SE.appendixDecoder (t, N, cs) o
    L.size ≤ 33 * (17 * t * paramΛ t ^ 3) + 5544 ∧
      L.depth ≤ 8 * Nat.clog 2 (64 * (t + 1)) ^ 3 + 84 := by
  let decoders := decoderAt SE.appendixDecoder (t, N, cs) o
  have h (j : Fin 33) := appendixDecoder_resources ht N (cs.getD (o + j.val) [])
  have hsize := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (h j).2)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsize
  change (∑ j, (decoders j).size) ≤ 33 * (17 * t * paramΛ t ^ 3) at hsize
  constructor
  · simp only [majorityLane, Circuit.size_comp, Circuit.size_append, Circuit.size_pi,
      laneConstants, Circuit.size_wiring, Nat.add_zero]
    exact Nat.add_le_add hsize appendixMajority_spec.1
  · have hD :
        (Circuit.pi decoders).program.depth ≤ 8 * Nat.clog 2 (64 * (t + 1)) ^ 3 :=
      program_depth_pi_le _ fun j => (h j).1
    have hconst : (laneConstants (4 * t)).program.depth = 0 := rfl
    have hp := program_depth_parallel_le (Circuit.pi decoders) (laneConstants (4 * t))
    rw [hconst, Nat.max_zero] at hp
    exact (program_depth_comp_le SE.appendixMajority _).trans
      ((Nat.add_le_add appendixMajority_spec.2.1 (hp.trans hD)).trans_eq (Nat.add_comm ..))

private theorem majorityLane_eval {t N : ℕ} (hN : 2 ≤ N) (hwidth : N ^ 2 < 2 ^ (4 * t))
    (cs : List (List ℕ)) (o : ℕ) (hcs : ∀ j : Fin 33, IsDecList t N (cs.getD (o + j) []))
    (x : Fin (4 * t) → Bool) :
    (majorityLane SE.appendixMajority SE.appendixDecoder (t, N, cs) o).eval x 0 =
      majority 33 (fun j : Fin 33 => dec t N (cs.getD (o + j) []) x) := by
  unfold majorityLane NandCircuit.eval
  rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_pi]
  have hc : (laneConstants (4 * t)).eval nandInterpretation (Fin.append x ![false, true]) =
      ![false, true] := by
    funext j
    exact Fin.append_right _ _ _
  rw [hc]
  change SE.appendixMajority.eval _ 0 = _
  rw [appendixMajority_spec.2.2]
  congr 1
  funext j
  exact appendixDecoder_eval hN hwidth _ (hcs j) x

private theorem restrict_size {t ell : ℕ} (C : NandCircuit (4 * t) 1) :
    (SE.restrictDecInputs t ell C).size = C.size := by
  simp [SE.restrictDecInputs]

private theorem restrict_depth_le {t ell : ℕ} (C : NandCircuit (4 * t) 1) :
    (SE.restrictDecInputs t ell C).depth ≤ C.depth := by
  exact (program_depth_comp_le C _).trans_eq (Nat.add_zero _)

private theorem restrict_eval {t ell : ℕ} (C : NandCircuit (4 * t) 1) (z : Fin ell → Bool) :
    (SE.restrictDecInputs t ell C).eval z = C.eval (SE.decSelector t ell z) := by
  unfold SE.restrictDecInputs NandCircuit.eval
  simp only [Circuit.eval_comp, Circuit.eval_wiring]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, SE.decSelector]
  · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]

/-- Levelling a restricted raw gadget preserves the slot budget of the wider circuit. -/
private theorem restrict_levelize {t ell : ℕ} (ht : 64 ≤ t) (hell : ell ≤ 4 * t)
    (C : NandCircuit (4 * t) 1)
    (hd : C.depth ≤ paramΓ t - 1) (hs : C.size ≤ 1200 * t * paramΛ t ^ 3)
    (f : List Bool → Bool)
    (hf : ∀ z : List Bool, C.eval (SE.decSelector t ell (fun i => z.getD i false)) 0 = f z) :
    let G := levelize (paramΓ t, ⟨ell + 2, SE.restrictDecInputs t ell C⟩)
    G.levels = paramΓ t ∧ G.inputs = ell ∧ G.size ≤ paramH t ∧ G.Computes f := by
  obtain ⟨hl, hi, hg, he⟩ :=
    levelize_spec (SE.restrictDecInputs t ell C) (two_le_paramΓ ht) ((restrict_depth_le C).trans hd)
  have hEval :
      (fun z : List Bool => (SE.restrictDecInputs t ell C).eval (fun i => z.getD i false) 0) = f := by
    funext z
    simpa only [restrict_eval] using hf z
  refine ⟨hl, hi, hg.trans ?_, hEval ▸ he⟩
  rw [restrict_size]
  exact (Nat.mul_le_mul_right _ (by omega)).trans (lane_level_size_bound ht)

private theorem mapped_decList_at {t ell N : ℕ} (hN : 2 ≤ N)
    (cs : List SE.Pair) {j : ℕ} (hj : j < cs.length) :
    IsDecList t N ((cs.map (SE.pairDecList t ell N)).getD j []) := by
  have hj' : j < (cs.map (SE.pairDecList t ell N)).length := by simpa only [List.length_map] using hj
  rw [List.getD_eq_getElem _ _ hj', List.getElem_map]
  exact pairDecList_isDecList t ell N hN _

private theorem selector_getD (t ell : ℕ) (z : List Bool) (i : Fin (4 * t)) :
    (List.ofFn (SE.decSelector t ell (fun j => z.getD j false))).getD i false =
      SE.decSelector t ell (fun j => z.getD j false) i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, dite_true, Option.getD_some]

set_option maxHeartbeats 800000 in
/-- The NAND lane generator uses both blocks and meets the stated size at a key modulus.
The construction follows Part I's `nand_lane_spec` and `level_lane_spec` with restricted inputs. -/
theorem laneNand_spec {t ell N : ℕ} (ht : 64 ≤ t) (hell : ell ≤ 4 * t)
    (hn : 2 ≤ N) (hw : N ^ 2 < 2 ^ (4 * t))
    (cs : List SE.Pair) (hcs : cs.length = 66) :
    let C := SE.laneNandGen (t, ell, N, cs)
    C.levels = paramΓ t ∧ C.inputs = ell ∧ C.size ≤ paramH t ∧
      C.Computes (SE.laneNandFn t ell N cs) := by
  let rows := cs.map (SE.pairDecList t ell N)
  let C := nandLane SE.appendixMajority SE.appendixDecoder (t, N, rows)
  have h0 := majorityLane_size_depth ht (N := N) rows 0
  have h33 := majorityLane_size_depth ht (N := N) rows 33
  apply restrict_levelize ht hell C
  · unfold C nandLane NandCircuit.depth
    refine (program_depth_comp_le _ _).trans ?_
    have hd₁ :
        (Circuit.oneGate (σ := nandSignature) .nand (id : Fin 2 → Fin 2)).program.depth ≤ 1 :=
      Program.depth_le_gateCount _
    refine (Nat.add_le_add hd₁ ((program_depth_parallel_le _ _).trans (max_le h0.2 h33.2))).trans ?_
    calc
      1 + (8 * Nat.clog 2 (64 * (t + 1)) ^ 3 + 84) =
        8 * Nat.clog 2 (64 * (t + 1)) ^ 3 + 85 := by omega
      _ ≤ _ := lane_depth_bound ht
  · unfold C nandLane
    rw [Circuit.size_comp, Circuit.size_append, Circuit.size_oneGate]
    refine (Nat.add_le_add_right (Nat.add_le_add h0.1 h33.1) 1).trans ?_
    calc
      _ = 66 * (17 * t * paramΛ t ^ 3) + 2 * 5544 + 1 := by ring
      _ ≤ _ := lane_gadget_size_bound ht
  · intro z
    let x := SE.decSelector t ell (fun i => z.getD i false)
    have hrows (o : ℕ) (ho : o ≤ 33) (j : Fin 33) :
        IsDecList t N (rows.getD (o + j) []) :=
      mapped_decList_at hn cs (by have := j.isLt; omega)
    have hNand :
        C.eval x 0 =
          !((majorityLane SE.appendixMajority SE.appendixDecoder (t, N, rows) 0).eval x 0 &&
            (majorityLane SE.appendixMajority SE.appendixDecoder (t, N, rows) 33).eval x 0) := by
      unfold C nandLane NandCircuit.eval
      rw [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append, nandInterpretation]
      rfl
    change C.eval x 0 = _
    rw [hNand, majorityLane_eval (t := t) hn hw rows 0 (hrows 0 (by decide)),
      majorityLane_eval (t := t) hn hw rows 33 (hrows 33 le_rfl)]
    simp only [SE.laneNandFn, LevelledHE.laneNandFn, selector_getD, Nat.zero_add, x, rows]

/-- The identity lane generator uses the first 33 pairs. This adapts Part I's
`ident_lane_spec` to the padded selectors and key-modulus arithmetic. -/
theorem laneIdent_spec {t ell N : ℕ} (ht : 64 ≤ t) (hell : ell ≤ 4 * t)
    (hn : 2 ≤ N) (hw : N ^ 2 < 2 ^ (4 * t))
    (cs : List SE.Pair) (hcs : cs.length = 33) :
    let C := SE.laneIdentGen (t, ell, N, cs)
    C.levels = paramΓ t ∧ C.inputs = ell ∧ C.size ≤ paramH t ∧
      C.Computes (SE.laneIdentFn t ell N cs) := by
  let rows := cs.map (SE.pairDecList t ell N)
  let C := majorityLane SE.appendixMajority SE.appendixDecoder (t, N, rows) 0
  have h := majorityLane_size_depth ht (N := N) rows 0
  apply restrict_levelize ht hell C
  · exact h.2.trans ((Nat.le_succ _).trans (lane_depth_bound ht))
  · refine h.1.trans ?_
    refine (Nat.le_add_right _ (33 * (17 * t * paramΛ t ^ 3) + 5544)).trans ?_
    exact (show
      33 * (17 * t * paramΛ t ^ 3) + 5544 + (33 * (17 * t * paramΛ t ^ 3) + 5544) =
        66 * (17 * t * paramΛ t ^ 3) + 2 * 5544 from by ring).le.trans
      ((Nat.le_succ _).trans (lane_gadget_size_bound ht))
  · intro z
    have hrows (j : Fin 33) : IsDecList t N (rows.getD (0 + j) []) :=
      mapped_decList_at hn cs (by have := j.isLt; omega)
    unfold C
    rw [majorityLane_eval (t := t) hn hw rows 0 hrows]
    simp only [SE.laneIdentFn, LevelledHE.laneIdentFn, selector_getD, Nat.zero_add, rows]

end LevelledHE.Lib.SECircuit

end
