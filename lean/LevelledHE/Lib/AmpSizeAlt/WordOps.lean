module

public import LevelledHE.Lib.AmpSizeAlt.KernelBasisTime
public import LevelledHE.Lib.AmpSizeAlt.SolveTimeNumeric
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Tactic.PolyTime

/-! Polynomial-time row operations on binary least representatives. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM ComputableInPolyTime
open scoped Matrix

/-- Matrix product in row-major order, with the output width supplied explicitly. -/
def mulModMatrix (r c : ℕ) (A B : KernelRows) : KernelRows :=
  let cols := transposeKernelRows c B.length B
  A.map fun row => cols.map (dotMod r row)

/-- Multiply a row-major matrix by a column vector. -/
abbrev mulModVector := solveResidualMod

/-- Replace the indicated column with the supplied vector's entries. -/
def updateColumnWords (i : ℕ) (col : List ℕ) (A : KernelRows) : KernelRows :=
  (A.zip col).map fun p => p.1.set i p.2

/-- Add binary residues coordinatewise. -/
def addModVector (r : ℕ) (xs ys : List ℕ) : List ℕ :=
  (xs.zip ys).map fun p => (p.1 + p.2) % r

/-- Subtract binary residues coordinatewise. -/
abbrev subModVector (r : ℕ) := subScaledMod r 1

/-- Transposition followed by modular dot products takes polynomial time. -/
theorem computableInPolyTime_mulModMatrix :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (KernelRows × KernelRows) => mulModMatrix x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encNat encUnary) (encProd encKernelRows encKernelRows)) encKernelRows := by
  let encIn := encProd (encProd encNat encUnary) (encProd encKernelRows encKernelRows)
  have hcols : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (KernelRows × KernelRows) =>
        transposeKernelRows x.1.2 x.2.2.length x.2.2) encIn encKernelRows := by
    polytime [transposeKernelRows]
  have hmul : ComputableInPolyTime
      (fun x : (ℕ × KernelRows) × KernelRows =>
        x.1.2.map fun row => x.2.map (dotMod x.1.1 row))
      (encProd (encProd encNat encKernelRows) encKernelRows) encKernelRows := by
    have _ := computableInPolyTime_dotMod
    polytime
  exact hmul.comp ((by polytime : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × (KernelRows × KernelRows) => (x.1.1, x.2.1))
    encIn (encProd encNat encKernelRows)).prod hcols)

/-- The matrix/vector product takes polynomial time. -/
theorem computableInPolyTime_mulModVector :
    ComputableInPolyTime (fun x : (ℕ × KernelRows) × List ℕ => mulModVector x.1.1 x.1.2 x.2)
      (encProd (encProd encNat encKernelRows) encKernelRow) encKernelRow := by
  have _ := computableInPolyTime_dotMod
  polytime [mulModVector, solveResidualMod]

/-- Column replacement takes polynomial time with a binary column index. -/
theorem computableInPolyTime_updateColumnWords :
    ComputableInPolyTime (fun x : (ℕ × List ℕ) × KernelRows => updateColumnWords x.1.1 x.1.2 x.2)
      (encProd (encProd encNat encKernelRow) encKernelRows) encKernelRows := by
  polytime [updateColumnWords]

/-- Modular vector addition takes polynomial time. -/
theorem computableInPolyTime_addModVector :
    ComputableInPolyTime (fun x : (ℕ × List ℕ) × List ℕ => addModVector x.1.1 x.1.2 x.2)
      (encProd (encProd encNat encKernelRow) encKernelRow) encKernelRow := by
  polytime [addModVector]

/-- Modular vector subtraction takes polynomial time. -/
theorem computableInPolyTime_subModVector :
    ComputableInPolyTime (fun x : (ℕ × List ℕ) × List ℕ => subModVector x.1.1 x.1.2 x.2)
      (encProd (encProd encNat encKernelRow) encKernelRow) encKernelRow := by
  have _ := computableInPolyTime_subScaledMod
  polytime [subModVector]

/-- Zipping two lists tabulated over the same finite type pairs entries in order. -/
theorem zip_ofFn_words {α β : Type} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [List.getElem_zip, List.getElem_ofFn]

private theorem map_range_eq_ofFn {α : Type} {c : ℕ} (f : ℕ → α) :
    (List.range c).map f = List.ofFn (fun i : Fin c => f i) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  rfl

private theorem transpose_words {r d c : ℕ} (B : Matrix (Fin d) (Fin c) (ZMod r)) :
    transposeKernelRows c d (kernelMatrixWords B) = kernelMatrixWords Bᵀ := by
  simp only [transposeKernelRows, map_range_eq_ofFn, kernelMatrixWords, kernelRowWord]
  apply congrArg List.ofFn
  funext j
  apply congrArg List.ofFn
  funext i
  simp only [List.getD_ofFn_eq_dite, Fin.isLt, dite_true, Fin.eta]
  rfl

/-- The product returns the exact row-major encoding of the field matrix product. -/
theorem mulModMatrix_words {r m d c : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin d) (ZMod r)) (B : Matrix (Fin d) (Fin c) (ZMod r)) :
    mulModMatrix r c (kernelMatrixWords A) (kernelMatrixWords B) = kernelMatrixWords (A * B) := by
  have hlen : (kernelMatrixWords B).length = d := by simp [kernelMatrixWords]
  rw [mulModMatrix, hlen, transpose_words]
  simp only [kernelMatrixWords, List.map_ofFn, Function.comp_def, dotMod_words]
  rfl

/-- The product returns the encoded field matrix/vector product. -/
theorem mulModVector_words {r m d : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin d) (ZMod r)) (v : Fin d → ZMod r) :
    mulModVector r (kernelMatrixWords A) (kernelRowWord v) = kernelRowWord (A *ᵥ v) := by
  simp only [mulModVector, solveResidualMod, kernelMatrixWords, List.map_ofFn, Function.comp_def,
    dotMod_words]
  rfl

/-- Updating a binary column gives the representation of the corresponding field update. -/
theorem updateColumnWords_words {r m c : ℕ}
    (A : Matrix (Fin m) (Fin c) (ZMod r)) (i : Fin c) (col : Fin m → ZMod r) :
    updateColumnWords i (kernelRowWord col) (kernelMatrixWords A) =
      kernelMatrixWords (A.updateCol i col) := by
  simp only [updateColumnWords, kernelMatrixWords, kernelRowWord, zip_ofFn_words,
    List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext j
  apply List.ext_getElem (by simp)
  intro k hset hlen
  simp only [List.getElem_set hset, List.getElem_ofFn]
  have hk : k < c := by simpa only [List.length_ofFn] using hlen
  change (if i.val = k then (col j).val else (A j ⟨k, hk⟩).val) =
    ((A.updateCol i col) j ⟨k, hk⟩).val
  rw [Matrix.updateCol_apply]
  by_cases h : i = ⟨k, hk⟩
  · have hv : i.val = k := congrArg Fin.val h
    rw [ite_eq_left hv, ite_eq_left h.symm]
  · have hv : i.val ≠ k := fun he => h (Fin.ext he)
    rw [ite_eq_right hv, ite_eq_right (Ne.symm h)]

/-- Modular list addition agrees with addition in the field. -/
theorem addModVector_words {r d : ℕ} [NeZero r] (xs ys : Fin d → ZMod r) :
    addModVector r (kernelRowWord xs) (kernelRowWord ys) = kernelRowWord (xs + ys) := by
  simp only [addModVector, kernelRowWord, zip_ofFn_words, List.map_ofFn, Function.comp_def,
    Pi.add_apply, ZMod.val_add]

/-- Modular list subtraction agrees with subtraction in the field. -/
theorem subModVector_words {r d : ℕ} [NeZero r] (xs ys : Fin d → ZMod r) :
    subModVector r (kernelRowWord xs) (kernelRowWord ys) = kernelRowWord (xs - ys) := by
  simpa only [subModVector, Nat.cast_one, one_smul] using subScaledMod_words 1 xs ys

end LevelledHE.Lib.AmpSizeAlt

end
