module

public import LevelledHE.Defs.G.GateExpansion
public import LevelledHE.Lib.GInfraAlt.GateFormal
public import CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta
public import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib.BitString
open Lib.GInfraAlt (gateBitScalar gateBitScalar_xor)

private def bitIndex {w : ℕ} (s : Finset (Fin w)) : Fin (2 ^ w) :=
  equivFin w fun i => decide (i ∈ s)

private def bitPositions (w k : ℕ) : Finset (Fin w) :=
  Finset.univ.filter fun i => k.testBit i.val

private theorem mem_bitPositions {w k : ℕ} (i : Fin w) :
    i ∈ bitPositions w k ↔ k.testBit i.val = true := by
  simp [bitPositions]

private theorem bitIndex_bitPositions {w : ℕ} (k : Fin (2 ^ w)) :
    bitIndex (bitPositions w k.val) = k := by
  apply (equivFin w).symm.injective
  ext i
  rw [bitIndex, Equiv.symm_apply_apply, equivFin_symm_apply]
  simp [mem_bitPositions]

private theorem bitPositions_sub_two_pow {w : ℕ} (k : ℕ) (i : Fin w) (hi : k.testBit i.val = true) :
    bitPositions w (k - 2 ^ i.val) = (bitPositions w k).erase i := by
  ext j
  rw [mem_bitPositions, Finset.mem_erase, mem_bitPositions, Nat.testBit_sub_two_pow hi]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact and_comm.trans (and_congr_left fun _ => ⟨fun h e => h (congrArg Fin.val e),
    fun h e => h (Fin.ext e)⟩)

private def mobiusPass (w : ℕ) (tab : Array Bool) (i : ℕ) : Array Bool :=
  Array.ofFn fun k : Fin (2 ^ w) =>
    let old := tab[k.val]?.getD false
    if k.val.testBit i then old ^^ tab[k.val - 2 ^ i]?.getD false else old

private theorem finRange_map (w : ℕ) : (List.finRange w).map Fin.val = List.range w := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem fold_zeta_bit (w : ℕ) (truth : ℕ → Bool) (steps : List (Fin w)) :
    ∀ k : Fin (2 ^ w),
      gateBitScalar (((steps.map Fin.val).foldl (mobiusPass w)
        (Array.ofFn fun j : Fin (2 ^ w) => truth j.val))[k.val]?.getD false) =
        yatesTransform (1 : ℕ) steps (fun s => gateBitScalar (truth (bitIndex s).val))
          (bitPositions w k.val) := by
  induction steps using List.reverseRecOn with
  | nil =>
    intro k
    simp [k.isLt, bitIndex_bitPositions k]
  | append_singleton steps i ih =>
    intro k
    simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
      List.foldl_nil, mobiusPass, Array.getElem?_ofFn, k.isLt, dite_true, Option.getD_some,
      yatesTransform_append, yatesTransform_cons, yatesTransform_nil, yatesPass, mem_bitPositions, one_nsmul]
    by_cases h : k.val.testBit i.val = true
    · simp only [h, ↓reduceIte, gateBitScalar_xor, ← bitPositions_sub_two_pow _ _ h]
      rw [← ih k]
      have hlt : k.val - 2 ^ i.val < 2 ^ w := (Nat.sub_le _ _).trans_lt k.isLt
      rw [← ih ⟨k.val - 2 ^ i.val, hlt⟩]
    · simp only [ite_eq_right h]
      exact ih k

/-- The binary subset transform is the parity of the unsigned zeta sum. -/
theorem binaryMobius_parity (w : ℕ) (truth : ℕ → Bool) (k : Fin (2 ^ w)) :
    gateBitScalar ((binaryMobius w truth)[k.val]?.getD false) =
      ((∑ S ∈ (Finset.univ.filter fun i : Fin w => k.val.testBit i.val).powerset,
        P2.bitNat (truth (equivFin w (fun i => decide (i ∈ S))).val) : ℕ) : ZMod 2) := by
  have h := fold_zeta_bit w truth (List.finRange w) k
  rw [finRange_map] at h
  change gateBitScalar ((binaryMobius w truth)[k.val]?.getD false) = _ at h
  rw [h, yatesTransform_one_apply (List.nodup_finRange w) _ (by simp)]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  change gateBitScalar (truth (bitIndex S).val) = (P2.bitNat (truth (bitIndex S).val) : ℕ)
  cases truth (bitIndex S).val <;> rfl

end LevelledHE.Lib.GRead

end
