module

public import LevelledHE.Lib.AmpSize.Solve
public import LevelledHE.Lib.AmpSizeAlt.KernelBasisTime
public import LevelledHE.Lib.AmpSizeAlt.SolveTimeNumeric
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-! Agreement of the numeric checked solver with the amplifier's finite-field solver. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped Matrix

private theorem augmentSolveRows_words {r d k : ℕ}
    (A : Matrix (Fin k) (Fin d) (ZMod r)) (y : Fin k → ZMod r) :
    augmentSolveRows (kernelMatrixWords A) (kernelRowWord y) =
      kernelMatrixWords (vecMulSolveMatrix Aᵀ y) := by
  apply List.ext_getElem (by simp [augmentSolveRows, kernelMatrixWords, kernelRowWord])
  intro i hi hj
  simp only [augmentSolveRows, kernelMatrixWords, kernelRowWord, List.getElem_map,
    List.getElem_zip, List.getElem_ofFn, vecMulSolveMatrix, List.ofFn_succ]
  rfl

private theorem normalizeSolveRow_words {r d : ℕ} [Fact r.Prime]
    (z : Fin (d + 1) → ZMod r) (hz : z 0 ≠ 0) :
    normalizeSolveRow r d (kernelRowWord z) =
      kernelRowWord (fun i : Fin d => -((z 0)⁻¹ * z i.succ)) := by
  have hr : r.Prime := Fact.out
  have : NeZero r := ⟨hr.ne_zero⟩
  have hzpos : 1 ≤ (z 0).val :=
    Nat.one_le_iff_ne_zero.mpr fun h => hz ((ZMod.val_eq_zero _).mp h)
  have hinv : (BinaryGcd.modInv (z 0).val r : ZMod r) = (z 0)⁻¹ := by
    rw [BinaryGcd.natCast_modInv_eq_inv_of_prime hr hzpos (ZMod.val_lt _),
      ZMod.natCast_zmod_val]
  have htail : (kernelRowWord z).drop 1 = kernelRowWord (fun i : Fin d => z i.succ) := by
    simp [kernelRowWord, List.ofFn_succ]
  have hzero : List.replicate d 0 = kernelRowWord (0 : Fin d → ZMod r) := by
    simp [kernelRowWord, List.ofFn_const]
  have hhead : (kernelRowWord z).getD 0 0 = (z 0).val :=
    kernelRowWord_getD z (0 : Fin (d + 1))
  rw [normalizeSolveRow, hhead, htail, hzero, subScaledMod_words, hinv]
  congr 1
  funext i
  simp [Pi.smul_apply, smul_eq_mul]

private theorem solveFromBasisMod_words {r d k : ℕ} [Fact r.Prime]
    (B : Matrix (Fin k) (Fin (d + 1)) (ZMod r)) :
    solveFromBasisMod r d (kernelMatrixWords (kernelBasis B)) =
      kernelRowWord (fun i : Fin d => -kernelVecAt B 0 i.succ) := by
  have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  let N := kernelBasis B
  let head (i : Fin (d + 1)) := N i 0
  have hheads : (kernelMatrixWords N).map (fun row => row.getD 0 0) = kernelRowWord head := by
    simp only [kernelMatrixWords, kernelRowWord, List.map_ofFn, Function.comp_def]
    exact congrArg List.ofFn (funext fun i => kernelRowWord_getD (N i) 0)
  unfold solveFromBasisMod
  rw [hheads]
  rcases sum_firstFlags_smul_eq head N with ⟨hzero, hpivot⟩ | ⟨j, hj, hmin, hpivot⟩
  · rw [kernelPivot_word_none head hzero, kernelVecAt, show kernelPivotAt B 0 = 0 from hpivot]
    simp [kernelRowWord, List.ofFn_const]
  · rw [kernelPivot_word_some head j hj hmin]
    change normalizeSolveRow r d ((kernelMatrixWords N).getD j []) = _
    rw [kernelMatrixWords_getD N j, kernelVecAt, show kernelPivotAt B 0 = N j from hpivot]
    simpa only [Pi.smul_apply, smul_eq_mul] using normalizeSolveRow_words (N j) hj

/-- The numeric elimination computes the exact least representatives of the library solver,
including on rank-deficient or inconsistent systems. -/
theorem vecMulSolveMod_words {r d k : ℕ} [Fact r.Prime]
    (A : Matrix (Fin k) (Fin d) (ZMod r)) (y : Fin k → ZMod r) :
    vecMulSolveMod r d (kernelMatrixWords A) (kernelRowWord y) =
      kernelRowWord (vecMulSolve Aᵀ y) := by
  rw [vecMulSolveMod, augmentSolveRows_words, kernelBasisMod_words, solveFromBasisMod_words]
  rfl

private theorem solveResidualMod_words {r d k : ℕ} [NeZero r]
    (A : Matrix (Fin k) (Fin d) (ZMod r)) (x : Fin d → ZMod r) :
    solveResidualMod r (kernelMatrixWords A) (kernelRowWord x) = kernelRowWord (A *ᵥ x) := by
  simp only [solveResidualMod, kernelMatrixWords, List.map_ofFn, Function.comp_def, dotMod_words]
  rfl

private theorem kernelRowWord_injective {r d : ℕ} [NeZero r] :
    Function.Injective (@kernelRowWord r d) := by
  intro u v huv
  funext i
  have h := congrArg (fun w : List ℕ => w.getD i 0) huv
  simp only [kernelRowWord_getD] at h
  exact ZMod.val_injective r h

/-- On every shaped prime-field input, the numeric solver returns the encoded checked solution.
The explicit residual test agrees even when elimination returns the zero vector. -/
theorem checkedSolveMod_words {r d k : ℕ} [Fact r.Prime]
    (A : Matrix (Fin k) (Fin d) (ZMod r)) (y : Fin k → ZMod r) :
    checkedSolveMod r d (kernelMatrixWords A) (kernelRowWord y) =
      (Lib.AmpSize.checkedSolve A y).map kernelRowWord := by
  have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  simp only [checkedSolveMod, vecMulSolveMod_words, solveResidualMod_words,
    Lib.AmpSize.checkedSolve, kernelRowWord_injective.eq_iff]
  split <;> rfl

private theorem length_encKernelRow_word_le {r k : ℕ} [NeZero r] (v : Fin k → ZMod r) :
    (encKernelRow (kernelRowWord v)).length ≤ k * (2 * (encNat r).length + 1) := by
  have h := length_encList_le encNat (kernelRowWord v) (b := (encNat r).length) (by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact length_encNat_mono (ZMod.val_lt (v i)).le)
  simpa only [kernelRowWord, List.length_ofFn] using h

/-- On the shaped inputs the machine's input length is polynomial in the dimensions and
the bit length of the modulus. -/
theorem length_encSolveInput_le {r d k : ℕ} [NeZero r]
    (A : Matrix (Fin k) (Fin d) (ZMod r)) (y : Fin k → ZMod r) :
    let b := (encNat r).length
    (encSolveInput (((r, d), kernelMatrixWords A), kernelRowWord y)).length ≤
      2 * (2 * (2 * b + 1 + d) + 1 + k * (2 * (d * (2 * b + 1)) + 1)) + 1 +
        k * (2 * b + 1) := by
  have hmat := length_encList_le encKernelRow (kernelMatrixWords A)
    (b := d * (2 * (encNat r).length + 1)) (by
      intro row hrow
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
      exact length_encKernelRow_word_le (A i))
  have hmat' : (encKernelRows (kernelMatrixWords A)).length ≤
      k * (2 * (d * (2 * (encNat r).length + 1)) + 1) := by
    simpa only [kernelMatrixWords, List.length_ofFn] using hmat
  have hy := length_encKernelRow_word_le y
  simp only [encSolveInput, encKernelInput, Cslib.Encoding.length_encProd, encUnary_apply,
    List.length_replicate]
  omega

end LevelledHE.Lib.AmpSizeAlt

end
