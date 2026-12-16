module

public import LevelledHE.Lib.AmpSizeAlt.WordLengths
public import LevelledHE.Lib.AmpSize.Experiments
import LevelledHE.Lib.AmpSize.Advice

/-! Polynomial length bounds for the amplifier input and arithmetic clocks. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Turing.MultiTapeTM
open LevelledHE.Lib.AmpSize

private theorem length_encNat_eq_size_local (a : ℕ) : (encNat a).length = a.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

private theorem length_amplifierParameters_le {r n reps trials threshold cutoff : ℕ}
    (hr : r ≤ n) (hreps : reps.size ≤ 4 * n + 20) (htrials : trials.size ≤ n + 5)
    (hthreshold : threshold.size ≤ 4 * n + 20) (hcutoff : cutoff < 2 ^ n) :
    (encList encNat [r, ampSamples n, reps, trials, threshold, cutoff]).length ≤ 120 * (n + 1) := by
  have hrsize := (Nat.size_le_self r).trans hr
  have hmsize := size_ampSamples_le n
  have hcsize := Nat.size_le.mpr hcutoff
  simp only [Cslib.Encoding.length_encList, length_encNat_eq_size_local, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
  omega

private theorem one_le_succ_pow (n d : ℕ) : 1 ≤ (n + 1) ^ d :=
  Nat.one_le_pow _ _ (Nat.succ_pos _)

private theorem succ_le_succ_pow {n d : ℕ} (hd : 1 ≤ d) : n + 1 ≤ (n + 1) ^ d := by
  simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) hd

private theorem ampSampleEncodingEnvelope_le (n : ℕ) :
    2 * (ampSamples n * (2 * (n * (3 * (n + 1))) + 1)) + 1 +
      ampSamples n * (3 * (n + 1)) ≤ 4353 * (n + 1) ^ 10 := by
  let s := n + 1
  have hrows : ampSamples n ≤ 256 * s ^ 8 := by
    rw [ampSamples, mul_pow]
    exact Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (Nat.le_succ n) 8)
  have hrow : n * (3 * s) ≤ 3 * s ^ 2 := calc
    _ ≤ s * (3 * s) := Nat.mul_le_mul_right _ (Nat.le_succ n)
    _ = _ := by ring
  have hs2 : 1 ≤ s ^ 2 := one_le_succ_pow n 2
  have hmatrix : ampSamples n * (2 * (n * (3 * s)) + 1) ≤ 1792 * s ^ 10 := calc
    _ ≤ (256 * s ^ 8) * (7 * s ^ 2) := Nat.mul_le_mul hrows (by omega)
    _ = _ := by ring
  have hlabels : ampSamples n * (3 * s) ≤ 768 * s ^ 10 := calc
    _ ≤ (256 * s ^ 8) * (3 * s) := Nat.mul_le_mul_right _ hrows
    _ = 768 * s ^ 9 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide))
  have hs10 : 1 ≤ s ^ 10 := one_le_succ_pow n 10
  change 2 * (ampSamples n * (2 * (n * (3 * s)) + 1)) + 1 +
      ampSamples n * (3 * s) ≤ 4353 * s ^ 10
  omega

/-- A common monomial bound for the decoded data used by the amplifier clock. -/
theorem length_encAmplifierSmallInput_le {r n reps trials threshold cutoff : ℕ} [NeZero r]
    (hr : r ≤ n) (hreps : reps.size ≤ 4 * n + 20) (htrials : trials.size ≤ n + 5)
    (hthreshold : threshold.size ≤ 4 * n + 20) (hcutoff : cutoff < 2 ^ n)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) :
    (encProd encUnary (encProd (encList encNat) (encProd encKernelRows encKernelRow))
      (n, [r, ampSamples n, reps, trials, threshold, cutoff], kernelMatrixWords A,
        kernelRowWord o)).length ≤ 5000 * (n + 1) ^ 10 := by
  have hparams := length_amplifierParameters_le hr hreps htrials hthreshold hcutoff
  have hsize := (Nat.size_le_self r).trans hr
  have hb : 2 * r.size + 1 ≤ 3 * (n + 1) := by omega
  have hwords : 2 * (encKernelRows (kernelMatrixWords A)).length + 1 +
      (encKernelRow (kernelRowWord o)).length ≤ 4353 * (n + 1) ^ 10 := calc
    _ ≤ 2 * (ampSamples n * (2 * (n * (2 * r.size + 1)) + 1)) + 1 +
        ampSamples n * (2 * r.size + 1) := by
      gcongr
      · exact length_encKernelRows_words_le A
      · exact length_encKernelRow_word_le o
    _ ≤ _ := by
      refine le_trans ?_ (ampSampleEncodingEnvelope_le n)
      gcongr
  have hn : n + 1 ≤ (n + 1) ^ 10 := succ_le_succ_pow (by decide)
  simp only [Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- The arithmetic clock's input length is bounded by the same monomial as the decoded data. -/
theorem length_ampInputArithmetic_le {r n reps trials threshold cutoff : ℕ} [NeZero r]
    (hr : r ≤ n) (hreps : reps.size ≤ 4 * n + 20) (htrials : trials.size ≤ n + 5)
    (hthreshold : threshold.size ≤ 4 * n + 20) (hcutoff : cutoff < 2 ^ n)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) :
    n + (encList encNat [r, ampSamples n, reps, trials, threshold, cutoff]).length +
      (encLPNInput r (ampSamples n) n (A, o)).length + 1 ≤ 5000 * (n + 1) ^ 10 := by
  have hparams := length_amplifierParameters_le hr hreps htrials hthreshold hcutoff
  have hsize := (Nat.size_le_self r).trans hr
  have hb : 2 * (r.size + 1) + 1 ≤ 3 * (n + 1) := by omega
  have hwords : (encLPNInput r (ampSamples n) n (A, o)).length ≤ 4353 * (n + 1) ^ 10 := calc
    _ ≤ 2 * (ampSamples n * (2 * (n * (2 * (r.size + 1) + 1)) + 1)) + 1 +
        ampSamples n * (2 * (r.size + 1) + 1) := length_encLPNInput_le _ _ _ _
    _ ≤ _ := by
      refine le_trans ?_ (ampSampleEncodingEnvelope_le n)
      gcongr
  have hn : n + 1 ≤ (n + 1) ^ 10 := succ_le_succ_pow (by decide)
  omega

/-- The Cartesian product of the reference and trial counters fits the work count. -/
theorem ampWorkCount_product_le (n reps trials : ℕ) :
    (reps + 1) * (trials + 1) ≤
      reps * (1 + (4 * n + 1) * trials) + trials + ampSamples n + 1 := by
  have ht : trials ≤ (4 * n + 1) * trials := by
    simpa only [one_mul] using Nat.mul_le_mul_right trials (show 1 ≤ 4 * n + 1 by omega)
  have h := Nat.mul_le_mul_left reps (Nat.add_le_add_left ht 1)
  calc
    _ = reps * (1 + trials) + trials + 1 := by ring
    _ ≤ _ := by omega

/-- A support call's encoded matrix, syndrome, and indices have cubic length. -/
theorem length_encSupportParameters_words_le {r n : ℕ} [NeZero r] (hr : r ≤ n)
    (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
    (y : Fin (3 * n + 1) → ZMod r) (i : Fin (4 * n + 1)) :
    (encSupportParameters ((r, n, i.val), (kernelMatrixWords G, kernelRowWord y))).length ≤
      200 * (n + 1) ^ 3 := by
  let s := n + 1
  have hrsize := (Nat.size_le_self r).trans hr
  have hisize := (Nat.size_le_self i.val).trans i.isLt.le
  have hb : 2 * r.size + 1 ≤ 3 * s := by dsimp only [s]; omega
  have hm : 3 * n + 1 ≤ 3 * s := by dsimp only [s]; omega
  have hd : 4 * n + 1 ≤ 4 * s := by dsimp only [s]; omega
  have hrow : (4 * n + 1) * (2 * r.size + 1) ≤ 12 * s ^ 2 := calc
    _ ≤ (4 * s) * (3 * s) := Nat.mul_le_mul hd hb
    _ = _ := by ring
  have hs2 : 1 ≤ s ^ 2 := one_le_succ_pow n 2
  have hmatrix : (encKernelRows (kernelMatrixWords G)).length ≤ 75 * s ^ 3 := calc
    _ ≤ (3 * n + 1) * (2 * ((4 * n + 1) * (2 * r.size + 1)) + 1) :=
      length_encKernelRows_words_le G
    _ ≤ (3 * s) * (25 * s ^ 2) := Nat.mul_le_mul hm (by omega)
    _ = _ := by ring
  have hlabels : (encKernelRow (kernelRowWord y)).length ≤ 9 * s ^ 3 := calc
    _ ≤ (3 * n + 1) * (2 * r.size + 1) := length_encKernelRow_word_le y
    _ ≤ (3 * s) * (3 * s) := Nat.mul_le_mul hm hb
    _ = 9 * s ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide))
  have hn : s ≤ s ^ 3 := succ_le_succ_pow (by decide)
  simp only [encSupportParameters, encPrefixWords, Cslib.Encoding.length_encProd,
    encUnary_apply, List.length_replicate, length_encNat_eq_size_local]
  change 2 * (2 * r.size + 1 + (2 * n + 1 + i.val.size)) + 1 +
    (2 * (encKernelRows (kernelMatrixWords G)).length + 1 +
      (encKernelRow (kernelRowWord y)).length) ≤ 200 * s ^ 3
  have hns : n + 1 = s := rfl
  omega

end LevelledHE.Lib.AmpSizeAlt

end
