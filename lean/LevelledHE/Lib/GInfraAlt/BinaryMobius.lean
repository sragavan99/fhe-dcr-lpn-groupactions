module

public import LevelledHE.Lib.GInfraAlt.GateFormal
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import CslibFrontier.Foundations.Data.BitString.Binary

/-! # Coefficients of the Boolean subset transform -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open Cslib G MvPolynomial
open scoped BigOperators

private def stepTable (w : ℕ) (table : Array Bool) (t : ℕ) : Array Bool :=
  Array.ofFn fun i : Fin (2 ^ w) =>
    let old := table[i.val]?.getD false
    if i.val.testBit t then old ^^ table[i.val - 2 ^ t]?.getD false else old

private theorem getD_stepTable (w : ℕ) (table : Array Bool) (t : ℕ) {mask : ℕ}
    (hm : mask < 2 ^ w) :
    (stepTable w table t)[mask]?.getD false =
      if mask.testBit t then table[mask]?.getD false ^^ table[mask - 2 ^ t]?.getD false
      else table[mask]?.getD false := by
  simp [stepTable, hm]

private def factor {V : Type} [DecidableEq V] {w : ℕ}
    (slot : V ≃ Fin w) (count : ℕ) (s : Finset V) (mask : ℕ) (i : V) : ZMod 2 :=
  if (slot i).val < count then
    if mask.testBit (slot i).val = decide (i ∈ s) then 1 else 0
  else if i ∈ s then gateBitScalar (mask.testBit (slot i).val) else 1

private theorem factor_step_of_ne {V : Type} [DecidableEq V] {w : ℕ}
    (slot : V ≃ Fin w) (count : ℕ) (s : Finset V) (mask : ℕ) (i : V) (hi : (slot i).val ≠ count) :
    factor slot (count + 1) s mask i = factor slot count s mask i := by
  have hiff : (slot i).val < count + 1 ↔ (slot i).val < count := by omega
  simp only [factor, hiff]

private theorem factor_clear_of_ne {V : Type} [DecidableEq V] {w : ℕ}
    (slot : V ≃ Fin w) (count : ℕ) (s : Finset V) (mask : ℕ) (i : V)
    (hi : (slot i).val ≠ count) (hmask : mask.testBit count = true) :
    factor slot count s (mask - 2 ^ count) i = factor slot count s mask i := by
  simp only [factor, Nat.testBit_sub_two_pow hmask, decide_eq_true hi, Bool.and_true]

private theorem product_step {V : Type} [Fintype V] [DecidableEq V] {w : ℕ}
    (slot : V ≃ Fin w) {count : ℕ} (hc : count < w) (s : Finset V) (mask : ℕ) :
    (∏ i : V, factor slot (count + 1) s mask i) =
      if mask.testBit count then (∏ i : V, factor slot count s mask i) +
        (∏ i : V, factor slot count s (mask - 2 ^ count) i)
      else ∏ i : V, factor slot count s mask i := by
  let p := slot.symm ⟨count, hc⟩
  have hp : (slot p).val = count := by simp [p]
  have hne (i : V) (hi : i ∈ Finset.univ.erase p) : (slot i).val ≠ count := by
    intro h
    apply (Finset.mem_erase.mp hi).1
    exact slot.injective (Fin.ext (h.trans hp.symm))
  have hstep : (∏ i ∈ Finset.univ.erase p, factor slot (count + 1) s mask i) =
      ∏ i ∈ Finset.univ.erase p, factor slot count s mask i :=
    Finset.prod_congr rfl fun i hi => factor_step_of_ne slot count s mask i (hne i hi)
  by_cases h : mask.testBit count = true
  · rw [ite_eq_left h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
      ← Finset.mul_prod_erase _ (factor slot count s mask) (Finset.mem_univ p),
      ← Finset.mul_prod_erase _ (factor slot count s (mask - 2 ^ count)) (Finset.mem_univ p), hstep]
    have hclear : (∏ i ∈ Finset.univ.erase p, factor slot count s (mask - 2 ^ count) i) =
        ∏ i ∈ Finset.univ.erase p, factor slot count s mask i :=
      Finset.prod_congr rfl fun i hi => factor_clear_of_ne slot count s mask i (hne i hi) h
    rw [hclear, ← add_mul]
    congr 1
    simp only [factor, hp, Nat.lt_succ_self, lt_self_iff_false, ite_false, ite_true, h,
      Nat.testBit_sub_two_pow h, ne_eq, not_true_eq_false, decide_false, Bool.and_false]
    by_cases hs : p ∈ s
    · simp [hs, gateBitScalar]
    · simpa only [hs, decide_false, Bool.true_eq_false, ite_false] using
        (show (0 : ZMod 2) = 1 + 1 by decide)
  · rw [ite_eq_right h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
      ← Finset.mul_prod_erase _ (factor slot count s mask) (Finset.mem_univ p), hstep]
    congr 1
    have hfalse : mask.testBit count = false := Bool.eq_false_iff.mpr h
    by_cases hs : p ∈ s <;> simp [factor, hp, hfalse, hs, gateBitScalar]

private theorem factor_zero_product {V : Type} [Fintype V] [DecidableEq V] {w : ℕ}
    (slot : V ≃ Fin w) (s : Finset V) (mask : ℕ) :
    (∏ i : V, factor slot 0 s mask i) = ∏ i ∈ s, gateBitScalar (mask.testBit (slot i).val) := by
  have hs : Finset.univ.filter (· ∈ s) = s := by ext; simp
  rw [← hs, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  simp only [factor, Nat.not_lt_zero, ite_false, hs]

/-- The variables whose positions are set in a mask. -/
def maskSupport {V : Type} [Fintype V] [DecidableEq V] {w : ℕ}
    (slot : V ≃ Fin w) (mask : ℕ) : Finset V :=
  Finset.univ.filter (fun i => mask.testBit (slot i).val)

private theorem factor_full_product {V : Type} [Fintype V] [DecidableEq V] {w : ℕ}
    (slot : V ≃ Fin w) (s : Finset V) (mask : ℕ) :
    (∏ i : V, factor slot w s mask i) = if maskSupport slot mask = s then 1 else 0 := by
  by_cases hs : maskSupport slot mask = s
  · rw [ite_eq_left hs]
    apply Finset.prod_eq_one
    intro i _
    have hb : mask.testBit (slot i).val = decide (i ∈ s) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, ← hs, maskSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [factor, (slot i).isLt, ite_true, hb]
  · rw [ite_eq_right hs]
    have he : ∃ i, mask.testBit (slot i).val ≠ decide (i ∈ s) := by
      by_contra! h
      apply hs
      ext i
      simp only [maskSupport, Finset.mem_filter, Finset.mem_univ, true_and, h i, decide_eq_true_eq]
    obtain ⟨i, hi⟩ := he
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [factor, (slot i).isLt, ite_true, ite_eq_right hi]

/-- For a truth table represented by products of bits, the implemented transform groups exactly
the coefficients of the products whose variables equal the set bits of the output mask. -/
theorem binaryMobius_eq_sum_support {V A : Type} [Fintype V] [DecidableEq V]
    {w : ℕ} (slot : V ≃ Fin w) (terms : Finset A) (support : A → Finset V) (coeff : A → ZMod 2)
    (truth : ℕ → Bool)
    (htruth : ∀ mask < 2 ^ w, gateBitScalar (truth mask) =
      ∑ a ∈ terms, coeff a * ∏ i ∈ support a, gateBitScalar (mask.testBit (slot i).val))
    {mask : ℕ} (hm : mask < 2 ^ w) :
    gateBitScalar ((binaryMobius w truth)[mask]?.getD false) =
      ∑ a ∈ terms, if maskSupport slot mask = support a then coeff a else 0 := by
  let tables (k : ℕ) := (List.range k).foldl (stepTable w)
    (Array.ofFn fun i : Fin (2 ^ w) => truth i.val)
  have invariant (k : ℕ) (hk : k ≤ w) (m : ℕ) (hm : m < 2 ^ w) :
      gateBitScalar ((tables k)[m]?.getD false) =
        ∑ a ∈ terms, coeff a * ∏ i : V, factor slot k (support a) m i := by
    induction k generalizing m with
    | zero =>
      simp only [tables, List.range_zero, List.foldl_nil, Array.getElem?_ofFn, hm,
        dite_true, Option.getD_some, factor_zero_product]
      exact htruth m hm
    | succ k ih =>
      have htable : tables (k + 1) = stepTable w (tables k) k := by
        simp only [tables, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [htable, getD_stepTable w _ k hm]
      by_cases h : m.testBit k = true
      · rw [ite_eq_left h, gateBitScalar_xor, ih (by omega) m hm,
          ih (by omega) (m - 2 ^ k) (lt_of_le_of_lt (Nat.sub_le _ _) hm), ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rw [product_step slot (by omega : k < w), ite_eq_left h, mul_add]
      · rw [ite_eq_right h, ih (by omega) m hm]
        apply Finset.sum_congr rfl
        intro a _
        rw [product_step slot (by omega : k < w), ite_eq_right h]
  change gateBitScalar ((tables w)[mask]?.getD false) = _
  rw [invariant w le_rfl mask hm]
  simp only [factor_full_product, mul_ite, mul_one, mul_zero]

theorem maskSupport_injective {V : Type} [Fintype V] [DecidableEq V] {w : ℕ} (slot : V ≃ Fin w) :
    Function.Injective (fun m : Fin (2 ^ w) => maskSupport slot m.val) := by
  intro m n h
  change maskSupport slot m.val = maskSupport slot n.val at h
  apply (BitString.equivFin w).symm.injective
  funext i
  rw [BitString.equivFin_symm_apply, BitString.equivFin_symm_apply]
  have hm (x : Fin (2 ^ w)) :
      slot.symm i ∈ maskSupport slot x.val ↔ x.val.testBit i.val = true := by
    simp only [maskSupport, Finset.mem_filter, Finset.mem_univ, true_and, slot.apply_symm_apply]
  apply Bool.eq_iff_iff.mpr
  rw [← hm m, ← hm n, h]

private noncomputable def supportMask {V : Type} [DecidableEq V] {w : ℕ}
    (slot : V ≃ Fin w) (s : Finset V) : Fin (2 ^ w) :=
  BitString.equivFin w (fun i => decide (slot.symm i ∈ s))

private theorem maskSupport_supportMask {V : Type} [Fintype V] [DecidableEq V] {w : ℕ}
    (slot : V ≃ Fin w) (s : Finset V) :
    maskSupport slot (supportMask slot s).val = s := by
  ext i
  simp only [maskSupport, Finset.mem_filter, Finset.mem_univ, true_and, supportMask,
    BitString.testBit_equivFin, Equiv.symm_apply_apply, decide_eq_true_eq]

/-- Evaluating the transformed coefficients recovers the original products at every assignment. -/
theorem binaryMobius_sum_products {V A : Type} [Fintype V] [DecidableEq V]
    {w : ℕ} (slot : V ≃ Fin w) (terms : Finset A) (support : A → Finset V) (coeff : A → ZMod 2)
    (truth : ℕ → Bool)
    (htruth : ∀ mask < 2 ^ w, gateBitScalar (truth mask) =
      ∑ a ∈ terms, coeff a * ∏ i ∈ support a, gateBitScalar (mask.testBit (slot i).val))
    (assign : V → Bool) :
    (∑ m : Fin (2 ^ w), gateBitScalar ((binaryMobius w truth)[m.val]?.getD false) *
      ∏ i ∈ maskSupport slot m.val, gateBitScalar (assign i)) =
        ∑ a ∈ terms, coeff a * ∏ i ∈ support a, gateBitScalar (assign i) := by
  classical
  calc
    _ = ∑ m : Fin (2 ^ w), ∑ a ∈ terms,
        (if maskSupport slot m.val = support a then coeff a else 0) *
          ∏ i ∈ maskSupport slot m.val, gateBitScalar (assign i) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [binaryMobius_eq_sum_support slot terms support coeff truth htruth m.isLt, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (supportMask slot (support a))]
      · simp only [maskSupport_supportMask, ite_true]
      · intro m _ hm
        have hn : maskSupport slot m.val ≠ support a := fun h =>
          hm (maskSupport_injective slot (h.trans (maskSupport_supportMask slot _).symm))
        simp only [ite_eq_right hn, zero_mul]
      · simp

/-- A monomial evaluates at bits as the product indexed by its support. -/
theorem boolEval_eq_sum_support_products {V : Type} (P : MvPolynomial V (ZMod 2))
    (assign : V → Bool) :
    boolEval assign P =
      ∑ d ∈ P.support, P.coeff d * ∏ i ∈ d.support, gateBitScalar (assign i) := by
  conv_lhs => rw [P.as_sum]
  simp only [boolEval, map_sum, eval_monomial, Finsupp.prod]
  apply Finset.sum_congr rfl
  intro d _
  apply congrArg (fun z => P.coeff d * z)
  apply Finset.prod_congr rfl
  intro i hi
  have h : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
  cases assign i <;> simp [h, gateBitScalar]

end LevelledHE.Lib.GInfraAlt
end
