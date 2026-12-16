module

public import LevelledHE.Lib.AmpSize.Streaming
public import LevelledHE.Lib.AmpSizeAlt.DrawTimeRank
public import LevelledHE.Lib.AmpSizeAlt.SolveTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.NodupEquivFin

/-! The deterministic support decoder after the amplifier has counted the successes. -/

public section

namespace LevelledHE.Lib.AmpSizeAlt

open LevelledHE.Lib.AmpSize Turing.MultiTapeTM ComputableInPolyTime

/-- The modulus, unary size, threshold, reference count, column counts, matrix, and labels. -/
abbrev SupportDecodeInput := (ℕ × ℕ) × (ℕ × ℕ × List ℕ × KernelRows × List ℕ)

abbrev encSupportDecodeInput : SupportDecodeInput ↪ List Bool :=
  encProd (encProd encNat encUnary)
    (encProd encNat (encProd encNat (encProd encKernelRow (encProd encKernelRows encKernelRow))))

private def supportIndicesWords (d threshold ref : ℕ) (counts : List ℕ) : List ℕ :=
  (List.range d).filter fun i =>
    decide (counts.getD i 0 ≤ ref + threshold ∧ ref ≤ counts.getD i 0 + threshold)

private def restrictSupportWords (G : KernelRows) (indices : List ℕ) : KernelRows :=
  G.map fun row => indices.map fun i => row.getD i 0

private def scatterSupportWords (d : ℕ) (indices solution : List ℕ) : List ℕ :=
  (List.range d).map fun i =>
    let j := indices.idxOf i
    if j < indices.length then solution.getD j 0 else 0

/-- Select columns by the counts, check size and rank, solve, and scatter the result. -/
def supportDecodeWords (r n threshold ref : ℕ) (counts : List ℕ) (G : KernelRows) (y : List ℕ) :
    Option (List ℕ) :=
  let d := 4 * n + 1
  let indices := supportIndicesWords d threshold ref counts
  let H := restrictSupportWords G indices
  if decide (4 * indices.length ≤ d) && fullColumnRankWords r indices.length H then
    (checkedSolveMod r indices.length H y).map (scatterSupportWords d indices)
  else none

private theorem computableInPolyTime_supportIndicesWords :
    ComputableInPolyTime (fun p : SupportDecodeInput =>
      supportIndicesWords (4 * p.1.2 + 1) p.2.1 p.2.2.1 p.2.2.2.1)
      encSupportDecodeInput (encList encUnary) := by
  have hinput : ComputableInPolyTime (id : SupportDecodeInput → SupportDecodeInput)
      encSupportDecodeInput encSupportDecodeInput := id'
  have hn := hinput.fst'.snd'
  have hd := unary_add' (unary_mul' (const 4) hn) (const 1)
  unfold supportIndicesWords
  refine filterWithInput (range.comp hd) ?_
  have harg := fst encSupportDecodeInput encUnary
  have hidx := snd encSupportDecodeInput encUnary
  have hthreshold := harg.snd'.fst'
  have href := harg.snd'.snd'.fst'
  have hcounts := harg.snd'.snd'.snd'.fst'
  have hvalue := (listGetD (encA := encNat) (encL := encKernelRow) 0).comp (hcounts.prod hidx)
  exact (binary_le' hvalue (binary_add' href hthreshold)).decide_and
    (binary_le' href (binary_add' hvalue hthreshold))

private theorem computableInPolyTime_restrictSupportWords :
    ComputableInPolyTime (fun p : KernelRows × List ℕ => restrictSupportWords p.1 p.2)
      (encProd encKernelRows (encList encUnary)) encKernelRows := by
  polytime [restrictSupportWords]

private theorem computableInPolyTime_scatterSupportWords :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => scatterSupportWords p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encUnary)) encKernelRow) encKernelRow := by
  polytime [scatterSupportWords]

/-- The complete support decoder is uniformly computable in polynomial time. -/
theorem computableInPolyTime_supportDecodeWords :
    ComputableInPolyTime (fun p : SupportDecodeInput =>
      supportDecodeWords p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      encSupportDecodeInput (encSilentOption encKernelRow) := by
  have hinput : ComputableInPolyTime (id : SupportDecodeInput → SupportDecodeInput)
      encSupportDecodeInput encSupportDecodeInput := id'
  have hn := hinput.fst'.snd'
  have hr := hinput.fst'.fst'
  have hG := hinput.snd'.snd'.snd'.snd'.fst'
  have hy := hinput.snd'.snd'.snd'.snd'.snd'
  have hd := unary_add' (unary_mul' (const 4) hn) (const 1)
  have hi := computableInPolyTime_supportIndicesWords
  have hc := (length_list encUnary).comp hi
  have hH := computableInPolyTime_restrictSupportWords.comp (hG.prod hi)
  have hparams := (hr.prod hc).prod hH
  have hrank := computableInPolyTime_fullColumnRankWords.comp hparams
  have hsize := unary_le' (unary_mul' (const 4) hc) hd
  have hsolve := computableInPolyTime_checkedSolveMod.comp (hparams.prod hy)
  have hpre := fst encSupportDecodeInput encKernelRow
  have hscatter := computableInPolyTime_scatterSupportWords.comp
    (((hd.comp hpre).prod (hi.comp hpre)).prod (snd encSupportDecodeInput encKernelRow))
  have hout := hsolve.optionMapWithInput
    (f := fun (p : SupportDecodeInput) (x : List ℕ) => scatterSupportWords (4 * p.1.2 + 1)
      (supportIndicesWords (4 * p.1.2 + 1) p.2.1 p.2.2.1 p.2.2.2.1) x)
    hscatter
  exact ((bool_and' hsize hrank).ite hout (const none)).of_enc_eq fun p => by
    simp only [supportDecodeWords, Function.comp_apply, id_eq]

private theorem mem_supportIndicesWords {d : ℕ} (threshold ref : ℕ)
    (counts : Fin d → ℕ) (i : Fin d) :
    i.val ∈ supportIndicesWords d threshold ref (List.ofFn counts) ↔
      i ∈ supportFromNatCounts threshold ref counts := by
  simp only [supportIndicesWords, supportFromNatCounts, List.mem_filter, List.mem_range, i.isLt,
    true_and, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, List.getD_ofFn_eq_dite,
    dite_true]

private theorem restrictSupportWords_words {r d k : ℕ}
    (G : Matrix (Fin k) (Fin d) (ZMod r)) {S : Finset (Fin d)} {indices : List ℕ}
    (order : Fin indices.length ≃ S)
    (horder : ∀ i, ((order i : S) : Fin d).val = indices.get i) :
    restrictSupportWords (kernelMatrixWords G) indices = kernelMatrixWords (restrictSupport G order) := by
  simp only [restrictSupportWords, kernelMatrixWords, List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext i
  apply List.ext_getElem (by simp [kernelRowWord])
  intro j _ hj
  have hj' : j < indices.length := by simpa [kernelRowWord] using hj
  let u : Fin indices.length := ⟨j, hj'⟩
  simp only [List.getElem_map, kernelRowWord, List.getElem_ofFn]
  change (kernelRowWord (G i)).getD (indices.get u) 0 = (G i (order u)).val
  rw [← horder u, kernelRowWord_getD]

private theorem scatterSupportWords_words {r d : ℕ} [Fact r.Prime] {S : Finset (Fin d)} {indices : List ℕ}
    (hnd : indices.Nodup) (hmem : ∀ i : Fin d, i.val ∈ indices ↔ i ∈ S)
    (order : Fin indices.length ≃ S)
    (horder : ∀ i, ((order i : S) : Fin d).val = indices.get i)
    (solution : Fin indices.length → ZMod r) :
    scatterSupportWords d indices (kernelRowWord solution) =
      kernelRowWord (extendSupport order solution) := by
  simp only [scatterSupportWords, ← List.map_coe_finRange_eq_range, List.map_map,
    kernelRowWord, List.ofFn_eq_map, Function.comp_def]
  apply congrArg (List.map · (List.finRange d))
  funext i
  by_cases hi : i ∈ S
  · let j := order.symm ⟨i, hi⟩
    have hget : indices.get j = i.val := by rw [← horder j, Equiv.apply_symm_apply]
    have hidx : indices.idxOf i.val = j.val := hget ▸ List.get_idxOf hnd j
    simp only [hidx, j.isLt, ite_true, extendSupport, dite_eq_left hi]
    simpa only [kernelRowWord, List.ofFn_eq_map] using kernelRowWord_getD solution j
  · have hnot : ¬ indices.idxOf i.val < indices.length := by
      simpa only [List.idxOf_lt_length_iff, hmem i] using hi
    simp only [ite_eq_right hnot, extendSupport, dite_eq_right hi, ZMod.val_zero]

/-- The numeric support decoder agrees with the field decoder on prime-field inputs. -/
theorem supportDecodeWords_eq {r n k : ℕ} [Fact r.Prime] (threshold ref : ℕ)
    (counts : Fin (4 * n + 1) → ℕ)
    (G : Matrix (Fin k) (Fin (4 * n + 1)) (ZMod r)) (y : Fin k → ZMod r) :
    supportDecodeWords r n threshold ref (List.ofFn counts) (kernelMatrixWords G) (kernelRowWord y) =
      (supportTestDecode G y (supportFromNatCounts threshold ref counts)).map kernelRowWord := by
  let d := 4 * n + 1
  let S := supportFromNatCounts threshold ref counts
  let indices := supportIndicesWords d threshold ref (List.ofFn counts)
  have hnd : indices.Nodup := (List.nodup_range).filter _
  have hmem (i : Fin d) : i.val ∈ indices ↔ i ∈ S := mem_supportIndicesWords threshold ref counts i
  have hlt (i : ℕ) (hi : i ∈ indices) : i < d := List.mem_range.mp (List.mem_of_mem_filter hi)
  let toSupport : {i // i ∈ indices} ≃ S :=
    { toFun := fun i => ⟨⟨i.val, hlt i.val i.property⟩, (hmem _).mp i.property⟩
      invFun := fun i => ⟨i.val.val, (hmem i.val).mpr i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let order := (List.Nodup.getEquiv indices hnd).trans toSupport
  have horder (i : Fin indices.length) : ((order i : S) : Fin d).val = indices.get i := rfl
  have hH := restrictSupportWords_words G order horder
  have hrank : (restrictSupport G order).rank = indices.length ↔
      indices.length ≤ (restrictSupport G order).rank :=
    ⟨fun h => h.ge, fun h => le_antisymm (restrictSupport G order).rank_le_width h⟩
  rw [show supportTestDecode G y (supportFromNatCounts threshold ref counts) =
    supportTestDecode G y S from rfl, supportTestDecode_eq_checkedSolve G y order]
  change (if decide (4 * indices.length ≤ d) && fullColumnRankWords r indices.length
        (restrictSupportWords (kernelMatrixWords G) indices) then
      (checkedSolveMod r indices.length (restrictSupportWords (kernelMatrixWords G) indices)
        (kernelRowWord y)).map (scatterSupportWords d indices)
    else none) = _
  rw [hH, fullColumnRankWords_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hrank]
  split
  · rw [checkedSolveMod_words, Option.map_map, Option.map_map]
    exact congrArg (fun f => (checkedSolve (restrictSupport G order) y).map f)
      (funext (scatterSupportWords_words hnd hmem order horder))
  · rfl

end LevelledHE.Lib.AmpSizeAlt

end
