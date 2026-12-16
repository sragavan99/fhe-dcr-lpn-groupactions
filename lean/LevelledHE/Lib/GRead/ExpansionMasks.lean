module

public import LevelledHE.Defs.G.GateInput
public import LevelledHE.Lib.GInfraAlt.GateFormal
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Combinatorics.Colex

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib

private def gateSlot (p : Grid) : GateVariable p ≃ Fin p.W :=
  (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin p.c))).prodCongr
    (Equiv.refl (Fin p.r × Fin p.uBits)) |>.trans
    ((Equiv.prodAssoc (Fin 2 × Fin p.c) (Fin p.r) (Fin p.uBits)).symm) |>.trans
    (((finProdFinEquiv (m := 2) (n := p.c)).prodCongr (Equiv.refl (Fin p.r))).prodCongr
      (Equiv.refl (Fin p.uBits))) |>.trans
    ((finProdFinEquiv (m := 2 * p.c) (n := p.r)).prodCongr (Equiv.refl (Fin p.uBits))) |>.trans
    (finProdFinEquiv (m := (2 * p.c) * p.r) (n := p.uBits))

private theorem gateSlot_val (p : Grid) (v : GateVariable p) : (gateSlot p v).val = v.index := by
  rcases v with ⟨⟨side, i⟩, j, k⟩
  have hside : (finTwoEquiv.symm side).val = P2.bitNat side := by cases side <;> rfl
  change k.val + p.uBits * (j.val + p.r * (i.val + p.c * (finTwoEquiv.symm side).val)) =
    ((P2.bitNat side * p.c + i.val) * p.r + j.val) * p.uBits + k.val
  rw [hside]
  ring

private theorem nodup_gateVariables (p : Grid) : (gateVariables p).Nodup := by
  change ((gateVariables p : List (GateVariable p)) : Multiset (GateVariable p)).Nodup
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  have hall : (gateVariables p).toFinset = Finset.univ := by
    ext ⟨⟨side, i⟩, j, k⟩
    cases side <;> simp [gateVariables]
  change (gateVariables p).toFinset.card = (gateVariables p).length
  rw [hall, Finset.card_univ, Fintype.card_congr (gateSlot p), Fintype.card_fin]
  simp [gateVariables, Grid.W, Nat.mul_assoc, two_mul, Nat.add_mul]

private theorem termMask_eq (p : Grid) (mask : ℕ) (hm : mask < 2 ^ p.W) :
    gateMonomialMask ((gateVariables p).filter fun v => mask.testBit v.index) = mask := by
  let term := (gateVariables p).filter fun v => mask.testBit v.index
  have hs : term.toFinset.map (gateSlot p).toEmbedding = (Finset.univ.filter (fun k : Fin p.W => mask.testBit k.val)) := by
    ext i
    rw [Finset.mem_map_equiv, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rcases (gateSlot p).surjective i with ⟨v, rfl⟩
    rcases v with ⟨⟨side, j⟩, k, t⟩
    simp only [Equiv.symm_apply_apply, term, List.mem_toFinset, List.mem_filter, gateSlot_val]
    cases side <;> simp [gateVariables]
  have hnat : ((Finset.univ.filter (fun k : Fin p.W => mask.testBit k.val))).map Fin.valEmbedding = mask.bitIndices.toFinset := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, List.mem_toFinset, Nat.mem_bitIndices]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hi
      have hil : i < p.W := by
        by_contra! h
        have hfalse := Nat.testBit_lt_two_pow (le_trans hm (Nat.pow_le_pow_right (by decide) h))
        simp_all
      exact ⟨⟨i, hil⟩, hi, rfl⟩
  unfold gateMonomialMask
  rw [← List.sum_toFinset _ ((nodup_gateVariables p).filter _)]
  change (∑ v ∈ term.toFinset, 2 ^ v.index) = mask
  simp_rw [← gateSlot_val]
  calc
    _ = ∑ i ∈ term.toFinset.map (gateSlot p).toEmbedding, 2 ^ i.val := by
      simp [Finset.sum_map]
    _ = ∑ i ∈ ((Finset.univ.filter (fun k : Fin p.W => mask.testBit k.val))).map Fin.valEmbedding, 2 ^ i := by
      rw [hs]
      simp [Finset.sum_map]
    _ = _ := by rw [hnat, Finset.sum_toFinset_bitIndices_two_pow]

/-- The length-prefixed output contains the masks whose entries of the transformed table are one. -/
theorem gateExpansion_masks (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p) :
    (gateExpansion p F left right).map gateMonomialMask =
      (List.range (2 ^ p.W)).filter (fun mask =>
        (binaryMobius p.W (fun m => gateFormalRead F left right (fun v => m.testBit v.index)))[mask]?.getD false) := by
  unfold gateExpansion
  rw [List.map_filterMap]
  have filter_eq (f : ℕ → Bool) (xs : List ℕ) :
      xs.filter f = xs.filterMap (fun x => if f x then some x else none) := by
    induction xs with
    | nil => rfl
    | cons a l ih => cases h : f a <;> simp [h, ih]
  rw [filter_eq]
  apply List.filterMap_congr rfl
  intro mask hm
  split <;> simp [termMask_eq p mask (List.mem_range.mp hm), *]

end LevelledHE.Lib.GRead

end
