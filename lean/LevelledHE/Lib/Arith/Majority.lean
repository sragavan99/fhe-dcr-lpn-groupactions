module

public import LevelledHE.Lib.Arith.SumTree
public import LevelledHE.Statements.lem_adder
public import LevelledHE.Statements.lem_majority

/-! Majority by a balanced tree of six-bit additions and a comparison with seventeen. -/

@[expose] public section

namespace LevelledHE.Lib.Arith

open Cslib Cslib.Circuits
open LevelledHE.Lib.DecCircuit (program_depth_comp_le)

private def majorityLeaf (i : Fin 33) : Circuit nandSignature (33 + 2) (6 + 2) :=
  Circuit.wiring nandSignature
    (Fin.addCases (m := 6) (n := 2) (fun j : Fin 6 => if j = 0 then Fin.castAdd 2 i else constWire 33 false)
      (Fin.natAdd 33))

private theorem majority_leaf_eval (i : Fin 33) (x : Fin 33 → Bool) :
    (majorityLeaf i).eval nandInterpretation (Fin.append x ![false, true]) =
      paddedBits 6 (x i).toNat := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    simp only [majorityLeaf, Circuit.eval_wiring, Function.comp_apply, Fin.addCases_left,
      paddedBits, Fin.append_left, bitsOf]
    split_ifs with hj
    · subst j
      rw [Fin.append_left]
      cases x i <;> rfl
    · rw [nand_input_const]
      symm
      apply Nat.testBit_lt_two_pow
      have hj' : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr (fun h => hj (Fin.ext h))
      have hpow : 2 ≤ 2 ^ j.val := by
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hj'
      cases x i <;> simp_all
  | right j =>
    simp [majorityLeaf, paddedBits]

private def majoritySum (A : NandCircuit (6 + 6) 7) : Circuit nandSignature (33 + 2) (6 + 2) :=
  Circuit.balanced (paddedAdd A) (paddedZero 33 6) ((List.finRange 33).map majorityLeaf)

/-- The adder and comparison specifications imply the size, depth and semantics of majority. -/
theorem majority_of_adder (h : Statements.lem_adder) : Statements.lem_majority := by
  obtain ⟨⟨adder, _, hadder⟩, cmp, _, hcmp⟩ := h
  obtain ⟨hAs, hAd, hAe⟩ := hadder 6 (by decide)
  obtain ⟨hCs, hCd, hCe⟩ := hcmp 6 17 (by decide) (by decide) (by decide)
  let sum := majoritySum (adder 6)
  let threshold := cmp (6, 17)
  refine ⟨threshold.comp sum, ?_, ?_, ?_⟩
  · have hsum : sum.size = 32 * (adder 6).size := by
      change (majoritySum (adder 6)).size = _
      unfold majoritySum
      rw [Circuit.size_balanced _ _ (by simp)]
      simp [Function.comp_def, majorityLeaf]
    rw [Circuit.size_comp, hsum]
    change (adder 6).size ≤ 168 at hAs
    change threshold.size ≤ 168 at hCs
    omega
  · have hsum : sum.program.depth ≤ 72 := by
      change (majoritySum (adder 6)).program.depth ≤ _
      unfold majoritySum
      refine (program_depth_balanced_le _ _ (d := 0) ?_ ?_).trans ?_
      · intro c hc
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        exact Nat.zero_le 0
      · intro _
        exact Nat.zero_le 0
      · have hbase := (padded_add_depth_le (adder 6)).trans hAd
        change (paddedAdd (adder 6)).program.depth ≤ 12 at hbase
        simp only [List.length_map, List.length_finRange, Nat.zero_add]
        exact Nat.mul_le_mul_right 6 hbase
    have hcomp := program_depth_comp_le threshold sum
    change threshold.program.depth ≤ 12 at hCd
    change (threshold.comp sum).program.depth ≤ 84
    omega
  · intro x
    have hsum : sum.eval nandInterpretation (Fin.append x ![false, true]) =
        paddedBits 6 (BitString.weight x) := by
      unfold sum majoritySum
      rw [add_tree_eval (adder 6) hAe _ majorityLeaf (List.finRange 33) _
        (fun i => (x i).toNat) (padded_zero_eval _ _ _) (fun i _ => majority_leaf_eval i x)]
      rw [BitString.weight_eq_sum_toNat, ← List.ofFn_eq_map, List.sum_ofFn]
    unfold NandCircuit.eval
    rw [Circuit.eval_comp, hsum]
    change threshold.eval (bitsOf 6 (BitString.weight x)) 0 = _
    have hw := BitString.weight_le_length x
    rw [hCe _ (by omega)]
    rfl

end LevelledHE.Lib.Arith

end
