module

public import LevelledHE.Lib.AmpSizeAlt.KernelBasisTimeLoop
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Foundations.Data.List.ZipSum
import Mathlib.Data.List.GetD

/-! Agreement of the numeric polynomial-time trial kernel with the ordered finite-field basis. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib.LinearAlgebra Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM
open Matrix

/-- A prime-field row as least representatives in increasing coordinate order. -/
def kernelRowWord {r d : ℕ} (v : Fin d → ZMod r) : List ℕ :=
  List.ofFn fun i => (v i).val

/-- A matrix as the row-major list of least representatives. -/
def kernelMatrixWords {r d e : ℕ} (A : Fin d → Fin e → ZMod r) : KernelRows :=
  List.ofFn fun i => kernelRowWord (A i)

/-- A valid index reads the least representative of its field element. -/
theorem kernelRowWord_getD {r d : ℕ} (v : Fin d → ZMod r) (i : Fin d) :
    (kernelRowWord v).getD i 0 = (v i).val := by
  rw [kernelRowWord, List.getD_ofFn_eq_dite, dite_eq_left i.isLt]

/-- A valid matrix row index reads that row in numeric form. -/
theorem kernelMatrixWords_getD {r d e : ℕ} (A : Fin d → Fin e → ZMod r) (i : Fin d) :
    (kernelMatrixWords A).getD i [] = kernelRowWord (A i) := by
  rw [kernelMatrixWords, List.getD_ofFn_eq_dite, dite_eq_left i.isLt]

/-- Numeric modular dot product agrees with the field dot product. -/
theorem dotMod_words {r d : ℕ} [NeZero r] (u v : Fin d → ZMod r) :
    dotMod r (kernelRowWord u) (kernelRowWord v) = (u ⬝ᵥ v).val := by
  simp only [dotMod, kernelRowWord, List.sum_map_zip_ofFn,
    ← ZMod.val_natCast, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val, dotProduct]

private theorem toZModVec_kernelRowWord {r d : ℕ} [NeZero r] (v : Fin d → ZMod r) :
    toZModVec r d (kernelRowWord v) = v := by
  funext i
  rw [toZModVec_apply, kernelRowWord_getD v i, ZMod.natCast_zmod_val]

/-- Numeric scaled subtraction agrees with subtraction in the field. -/
theorem subScaledMod_words {r d : ℕ} [NeZero r] (c : ℕ) (u v : Fin d → ZMod r) :
    subScaledMod r c (kernelRowWord u) (kernelRowWord v) = kernelRowWord (u - (c : ZMod r) • v) := by
  have h := toZModVec_subScaledMod (NeZero.pos r) c
    (v := kernelRowWord u) (row := kernelRowWord v) (N := d)
    (by simp [kernelRowWord]) (by simp [kernelRowWord])
  rw [toZModVec_kernelRowWord, toZModVec_kernelRowWord] at h
  apply List.ext_getElem (by simp [subScaledMod_length, kernelRowWord])
  intro i hi hj
  have hcoord : i < d := by simpa [kernelRowWord] using hj
  have hval := congrArg ZMod.val (congrFun h ⟨i, hcoord⟩)
  have hlt := subScaledMod_mem_lt (NeZero.pos r) c (kernelRowWord u) (kernelRowWord v)
    (List.getElem_mem hi)
  rw [toZModVec_apply, List.getD_eq_getElem _ _ hi, ZMod.val_natCast_of_lt hlt] at hval
  simpa only [kernelRowWord, List.getElem_ofFn] using hval

/-- A zero field vector has no nonzero numeric pivot. -/
theorem kernelPivot_word_none {r d : ℕ} [NeZero r] (u : Fin d → ZMod r) (h : u = 0) :
    kernelPivot (kernelRowWord u) = none := by
  rw [kernelPivot, List.find?_eq_none]
  intro i hi
  have hi' : i < d := by simpa [kernelRowWord] using hi
  rw [kernelRowWord_getD u ⟨i, hi'⟩]
  simp [h]

/-- The first nonzero field coordinate gives the pivot in the numeric row. -/
theorem kernelPivot_word_some {r d : ℕ} [NeZero r] (u : Fin d → ZMod r) (p : Fin d)
    (hp : u p ≠ 0) (hmin : ∀ i : Fin d, i < p → u i = 0) :
    kernelPivot (kernelRowWord u) = some p.val := by
  rw [kernelPivot, List.find?_eq_some_iff_getElem]
  refine ⟨?_, p.val, by simp [kernelRowWord], by simp, ?_⟩
  · rw [kernelRowWord_getD u p]
    simpa [ZMod.val_eq_zero] using hp
  · intro j hj
    have hj' : j < d := hj.trans p.isLt
    simp only [List.getElem_range]
    rw [kernelRowWord_getD u ⟨j, hj'⟩, hmin ⟨j, hj'⟩ hj]
    simp

private theorem kernelStepMod_words {r d : ℕ} [Fact r.Prime]
    (a : Fin d → ZMod r) (N : Fin d → Fin d → ZMod r) :
    kernelStepMod r (kernelRowWord a) (kernelMatrixWords N) = kernelMatrixWords (kernelStep a N) := by
  have hr : r.Prime := Fact.out
  have : NeZero r := ⟨hr.ne_zero⟩
  have hvals : kernelRowValues r (kernelRowWord a) (kernelMatrixWords N) =
      kernelRowWord (rowValues a N) := by
    simp only [kernelRowValues, kernelMatrixWords, List.map_ofFn, Function.comp_def, dotMod_words]
    rfl
  let b := rowValues a N
  rw [kernelStepMod, hvals]
  change (match kernelPivot (kernelRowWord b) with
    | none => kernelMatrixWords N
    | some j => kernelUpdateWord r (kernelMatrixWords N) (kernelRowWord b) j) = _
  by_cases hb : b = 0
  · rw [kernelPivot_word_none _ hb]
    change kernelMatrixWords N = _
    congr 1
    funext i
    have hi : rowValues a N i = 0 := congrFun hb i
    simp [kernelStep, hi]
  · obtain ⟨j, hj, hmin, hflags⟩ := exists_firstFlags_eq_single hb
    have hpivot : pivotVec a N = N j := by
      rw [pivotVec, show firstFlags (rowValues a N) = _ from hflags]
      simp [Pi.single_apply]
    have hpos : 1 ≤ (b j).val :=
      Nat.one_le_iff_ne_zero.mpr (fun h => hj ((ZMod.val_eq_zero _).mp h))
    have hinv : (BinaryGcd.modInv (b j).val r : ZMod r) = (b j)⁻¹ := by
      rw [BinaryGcd.natCast_modInv_eq_inv_of_prime hr hpos (ZMod.val_lt _), ZMod.natCast_zmod_val]
    rw [kernelPivot_word_some _ j hj hmin]
    change kernelUpdateWord r (kernelMatrixWords N) (kernelRowWord b) j = _
    unfold kernelUpdateWord
    rw [kernelMatrixWords_getD N j, kernelRowWord_getD b j]
    apply List.ext_getElem (by simp [kernelMatrixWords])
    intro i hi hright
    have hi' : i < d := by simpa [kernelMatrixWords] using hright
    let k : Fin d := ⟨i, hi'⟩
    simp only [List.getElem_map, List.getElem_range]
    conv_rhs => simp only [kernelMatrixWords, List.getElem_ofFn]
    change subScaledMod r ((kernelRowWord b).getD k 0 * BinaryGcd.modInv (b j).val r)
      ((kernelMatrixWords N).getD k []) (kernelRowWord (N j)) = kernelRowWord (kernelStep a N k)
    rw [kernelRowWord_getD b k, kernelMatrixWords_getD N k, subScaledMod_words,
      Nat.cast_mul, ZMod.natCast_zmod_val, hinv, kernelStep, hpivot, div_eq_mul_inv]
    rfl

private theorem identityKernelRows_words {r d : ℕ} [Fact r.Prime] :
    identityKernelRows d = kernelMatrixWords (fun i : Fin d => (Pi.single i 1 : Fin d → ZMod r)) := by
  apply List.ext_getElem (by simp [identityKernelRows, kernelMatrixWords])
  intro i _ hi
  have hi' : i < d := by simpa [kernelMatrixWords] using hi
  simp only [identityKernelRows, kernelMatrixWords, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp [kernelRowWord])
  intro j _ hj
  have hj' : j < d := by simpa [kernelRowWord] using hj
  have hone : ((1 : ZMod r)).val = 1 := by
    have hr : r.Prime := Fact.out
    simpa only [Nat.cast_one] using
      (ZMod.val_natCast_of_lt hr.one_lt : ((1 : ℕ) : ZMod r).val = 1)
  simp only [kernelRowWord, List.getElem_map, List.getElem_range, List.getElem_ofFn, Pi.single_apply]
  by_cases hij : i = j
  · subst j
    simp [hone]
  · have hji : (⟨j, hj'⟩ : Fin d) ≠ ⟨i, hi'⟩ := fun h => hij (Fin.ext_iff.mp h).symm
    simp [hij, hji]

private theorem kernelBasisUpTo_words {r d e : ℕ} [Fact r.Prime]
    (A : Matrix (Fin e) (Fin d) (ZMod r)) {k : ℕ} (hk : k ≤ e) :
    ((kernelMatrixWords A).take k).foldl (fun N a => kernelStepMod r a N) (identityKernelRows d) =
      kernelMatrixWords (kernelBasisUpTo A k) := by
  induction k with
  | zero => simpa only [List.take_zero, List.foldl_nil, kernelBasisUpTo] using identityKernelRows_words
  | succ k ih =>
    have hke : k < e := hk
    rw [List.take_succ_eq_append_getElem (by simpa [kernelMatrixWords] using hke),
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hk),
      kernelBasisUpTo, dite_eq_left hke]
    simp only [kernelMatrixWords, List.getElem_ofFn]
    exact kernelStepMod_words (A ⟨k, hke⟩) (kernelBasisUpTo A k)

/-- Modular elimination reproduces the library basis on any rectangular prime-field matrix. -/
theorem kernelBasisMod_words {r d e : ℕ} [Fact r.Prime]
    (A : Matrix (Fin e) (Fin d) (ZMod r)) :
    kernelBasisMod r d (kernelMatrixWords A) = kernelMatrixWords (kernelBasis A) := by
  have h := kernelBasisUpTo_words A le_rfl
  rw [List.take_of_length_le (by simp [kernelMatrixWords])] at h
  exact h

private theorem transposeKernelRows_words {r d e : ℕ}
    (A : Matrix (Fin d) (Fin e) (ZMod r)) :
    transposeKernelRows e d (kernelMatrixWords A) = kernelMatrixWords Aᵀ := by
  apply List.ext_getElem (by simp [kernelMatrixWords, transposeKernelRows])
  intro j _ hj
  have hj' : j < e := by simpa [kernelMatrixWords] using hj
  simp only [transposeKernelRows, kernelMatrixWords, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp [kernelRowWord])
  intro i _ hi
  have hi' : i < d := by simpa [kernelRowWord] using hi
  simp only [List.getElem_map, List.getElem_range, kernelRowWord, List.getElem_ofFn]
  change ((kernelMatrixWords A).getD (⟨i, hi'⟩ : Fin d) []).getD (⟨j, hj'⟩ : Fin e) 0 = _
  rw [kernelMatrixWords_getD A ⟨i, hi'⟩, kernelRowWord_getD (A ⟨i, hi'⟩) ⟨j, hj'⟩]
  rfl

private theorem kernelRowWord_any {r d : ℕ} [Fact r.Prime] (v : Fin d → ZMod r) :
    (kernelRowWord v).any (· != 0) = decide (v ≠ 0) := by
  have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  apply Bool.eq_iff_iff.mpr
  simp only [kernelRowWord, List.any_eq_true, List.mem_ofFn, bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, hi⟩ h
    exact hi (by simp [h])
  · intro hv
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hz
      exact hv (funext hz)
    exact ⟨(v i).val, ⟨i, rfl⟩, fun he => hi ((ZMod.val_eq_zero _).mp he)⟩

private theorem filter_nonzero_kernelMatrixWords {r d : ℕ} [Fact r.Prime]
    (A : Fin d → Fin d → ZMod r) :
    (kernelMatrixWords A).filter (fun row => row.any (· != 0)) =
      (nonzeroIndexList A).map (fun i => kernelRowWord (A i)) := by
  rw [kernelMatrixWords, List.ofFn_eq_map, List.filter_map, nonzeroIndexList]
  change ((List.finRange d).filter (fun i => (kernelRowWord (A i)).any (· != 0))).map
      (fun i => kernelRowWord (A i)) = _
  simp only [kernelRowWord_any]

/-- The machine computes the exact existing ordered basis, including its zero fallback. -/
theorem trialLeftKernelBasisWords_eq {r n : ℕ} [Fact r.Prime]
    (A : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)) :
    trialLeftKernelBasisWords r n (kernelMatrixWords A) = kernelMatrixWords (trialLeftKernelBasis A) := by
  rw [trialLeftKernelBasisWords, transposeKernelRows_words, kernelBasisMod_words,
    selectKernelRows, filter_nonzero_kernelMatrixWords, trialLeftKernelBasis]
  simp only [List.length_map]
  set N := kernelBasis Aᵀ
  split_ifs with h
  · apply List.ext_getElem (by simp [h, kernelMatrixWords])
    intro i hi hj
    simp only [List.getElem_map, kernelMatrixWords, List.getElem_ofFn]
    rfl
  · simp only [kernelMatrixWords, kernelRowWord, Matrix.zero_apply, ZMod.val_zero, List.ofFn_const]

end LevelledHE.Lib.AmpSizeAlt

end
