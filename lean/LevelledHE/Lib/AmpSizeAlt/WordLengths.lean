module

public import LevelledHE.Defs.Assumptions
public import LevelledHE.Lib.AmpSizeAlt.KernelBasisTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary

/-! Bit-length bounds for framed rows and LPN challenge words. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Turing.MultiTapeTM

/-- A framed row has one binary word with a delimiter for each field entry. -/
theorem length_encKernelRow_word_le {r n : ℕ} [NeZero r] (v : Fin n → ZMod r) :
    (encKernelRow (kernelRowWord v)).length ≤ n * (2 * r.size + 1) := by
  simpa only [kernelRowWord, List.length_ofFn] using
    length_encList_le encNat (kernelRowWord v) (b := r.size) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size (v i).val_lt.le)

/-- The matrix encoding frames a list of row encodings. -/
theorem length_encKernelRows_words_le {r m n : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) (ZMod r)) :
    (encKernelRows (kernelMatrixWords A)).length ≤ m * (2 * (n * (2 * r.size + 1)) + 1) := by
  simpa only [kernelMatrixWords, List.length_ofFn] using
    length_encList_le encKernelRow (kernelMatrixWords A) (b := n * (2 * r.size + 1)) (by
      intro row hrow
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
      exact length_encKernelRow_word_le (A i))

private theorem length_signed_row_le {r n : ℕ} [NeZero r] (v : Fin n → ZMod r) :
    (encList encIntBin (List.ofFn fun i => ZMod.cast (v i))).length ≤ n * (2 * (r.size + 1) + 1) := by
  simpa only [List.length_ofFn] using
    length_encList_le encIntBin (List.ofFn fun i => ZMod.cast (v i)) (b := r.size + 1) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      simp only [length_encIntBin, ZMod.cast_eq_val, Int.natAbs_natCast]
      exact Nat.succ_le_succ (Nat.size_le_size (v i).val_lt.le))

/-- Both dimensions and the bit length of the modulus bound the LPN encoding length. -/
theorem length_encLPNInput_le (r m n : ℕ) [NeZero r]
    (p : Matrix (Fin m) (Fin n) (ZMod r) × (Fin m → ZMod r)) :
    (encLPNInput r m n p).length ≤
      2 * (m * (2 * (n * (2 * (r.size + 1) + 1)) + 1)) + 1 + m * (2 * (r.size + 1) + 1) := by
  rw [Cslib.Encoding.length_encProd]
  change 2 * (encList (encList encIntBin)
    (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => ZMod.cast (p.1 i j))).length + 1 +
      (encList encIntBin (List.ofFn fun i : Fin m => ZMod.cast (p.2 i))).length ≤ _
  have hrows := length_encList_le (encList encIntBin)
    (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => ZMod.cast (p.1 i j))
    (b := n * (2 * (r.size + 1) + 1)) (by
      intro row hrow
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
      exact length_signed_row_le (p.1 i))
  simp only [List.length_ofFn] at hrows
  have hy := length_signed_row_le p.2
  omega

end LevelledHE.Lib.AmpSizeAlt

end
