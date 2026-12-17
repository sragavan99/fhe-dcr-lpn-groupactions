module

public import LevelledHE.Defs.SE.AppCircuit
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open SE
open scoped BigOperators

/-- At the decoder widths, every accepted key modulus fits the Appendix B arithmetic. -/
theorem keyModulus_decoder_bounds {π : SE.TransitionParams} {N : ℕ} (ht : 64 ≤ π.t)
    (hN : IsKeyModulus π N) : 2 ≤ N ∧ N ^ 2 < 2 ^ (4 * π.t) := by
  constructor
  · exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (by omega : 1 ≤ 2 * π.t - 2)).trans hN.2.1
  · rw [show 4 * π.t = (2 * π.t) * 2 by omega, pow_mul]
    exact Nat.pow_lt_pow_left hN.2.2.1 (by decide)

/-- Every entry of the padded pair list fits a residue word. -/
theorem pairDecList_isDecList (t ell N : ℕ) (hN : 2 ≤ N) (c : Pair) :
    IsDecList t N (pairDecList t ell N c) := by
  let : NeZero (N ^ 2) := ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩
  refine ⟨List.length_ofFn, ?_⟩
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  split_ifs
  · exact Nat.mod_lt _ (Nat.pow_pos (by omega))
  · exact ZMod.val_lt _
  · exact Nat.one_lt_pow (by decide) (by omega)

theorem decSelector_zero (t ell : ℕ) (z : Fin ell → Bool) (i : Fin (4 * t))
    (hi : i.val = 0) : decSelector t ell z i = true := by
  simp only [decSelector, decSelectorWire, hi, ite_true, Arith.nand_input_const]

theorem decSelector_of_pos (t ell : ℕ) (z : Fin ell → Bool) (i : Fin (4 * t))
    (hi : i.val ≠ 0) :
    decSelector t ell z i = if h : i.val - 1 < ell then z ⟨i.val - 1, h⟩ else false := by
  simp only [decSelector, decSelectorWire, ite_eq_right hi]
  split_ifs <;> simp only [Fin.append_left, Arith.nand_input_const]

private theorem testBit_sum (n x : ℕ) :
    (∑ i ∈ Finset.range n, 2 ^ i * (x.testBit i).toNat) = x % 2 ^ n := by
  rw [← Fin.sum_univ_eq_sum_range, ← Nat.ofBits_testBit]
  simpa only [Nat.mul_comm] using Arith.sum_bit_weights (fun i : Fin n => x.testBit i)

/-- The selector keeps `c₂` and uses the little-endian exponent on the inverse powers,
adapting Part I's `selected_product_mod` to the padded input. -/
theorem selectedProduct_pair_mod (t ell N : ℕ) (hN : 2 ≤ N) (hwidth : ell + 1 ≤ 4 * t)
    (c : Pair) (x : ℕ) (hx : x < 2 ^ ell) :
    selectedProduct t (pairDecList t ell N c) (decSelector t ell (bitsOf ell x)) % N ^ 2 =
      (pairCore N x c).val := by
  let : NeZero (N ^ 2) := ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩
  let a : ZMod (N ^ 2) := (inverseResidue N c.1 : ℕ)
  let factor (i : ℕ) : ZMod (N ^ 2) :=
    if i = 0 then (c.2 : ZMod (N ^ 2)) else a ^ (2 ^ (i - 1) * (x.testBit (i - 1)).toNat)
  have hcast :
      (selectedProduct t (pairDecList t ell N c) (decSelector t ell (bitsOf ell x)) :
        ZMod (N ^ 2)) = pairCore N x c := by
    unfold selectedProduct
    rw [Nat.cast_prod]
    simp only [Nat.cast_pow]
    trans ∏ i : Fin (4 * t), factor i
    · apply Finset.prod_congr rfl
      intro i _
      simp only [pairDecList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt,
        dite_true, Option.getD_some, factor]
      by_cases hi : i.val = 0
      · simp [decSelector_zero t ell (bitsOf ell x) i hi, hi, ZMod.natCast_mod]
      · rw [decSelector_of_pos t ell (bitsOf ell x) i hi]
        by_cases h : i.val - 1 < ell
        · have hle : i.val ≤ ell := by omega
          simp only [ite_eq_right hi, h, dite_true, ite_eq_left hle, squarings, a,
            ZMod.natCast_zmod_val, ← pow_mul, bitsOf]
        · have hle : ¬ i.val ≤ ell := by omega
          have hbit : x.testBit (i.val - 1) = false :=
            Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hi, h, hle, hbit]
    · rw [Fin.prod_univ_eq_prod_range]
      have hshort :
          (∏ i ∈ Finset.range (ell + 1), factor i) = ∏ i ∈ Finset.range (4 * t), factor i := by
        apply Finset.prod_subset (Finset.range_mono hwidth)
        intro i _ hi
        simp only [Finset.mem_range] at hi
        have hle : ell ≤ i - 1 := by omega
        have hbit : x.testBit (i - 1) = false :=
          Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hle))
        simp [factor, show i ≠ 0 by omega, hbit]
      rw [← hshort, Finset.prod_range_succ']
      simp only [factor, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true]
      rw [Finset.prod_pow_eq_pow_sum, testBit_sum, Nat.mod_eq_of_lt hx, mul_comm]
      rfl
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast

/-- The padded decoder's test agrees with the pair test on units at the same key modulus. -/
theorem decSE_eq_bitX (t ell N : ℕ) (hN : 2 ≤ N) (hwidth : ell + 1 ≤ 4 * t)
    (c : Pair) (hc : PairUnit N c) (x : ℕ) (hx : x < 2 ^ ell) :
    decSE t ell N c (bitsOf ell x) = bitX N x c := by
  simp only [decSE, dec, bitX, ite_eq_left hc, selectedProduct_pair_mod t ell N hN hwidth c x hx]

end LevelledHE.Lib.SECircuit

end
