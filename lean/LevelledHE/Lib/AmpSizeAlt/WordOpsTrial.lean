module

public import LevelledHE.Lib.AmpSize.Streaming
public import LevelledHE.Lib.AmpSizeAlt.WordOps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.PolyTime

/-! Weighted trial data and candidate validation on binary least representatives. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Turing.MultiTapeTM ComputableInPolyTime
open scoped Matrix

/-- Select the trial's ordered matrix rows and multiply each by its sampled factor. -/
def trialRowsWords (r : ℕ) (A : KernelRows) (idx weights : List ℕ) : KernelRows :=
  (idx.zip weights).map fun p => (A[p.1]?.getD []).map fun x => (p.2 * x) % r

/-- Select the trial's ordered labels and multiply each by its sampled factor. -/
def trialLabelsWords (r : ℕ) (o idx weights : List ℕ) : List ℕ :=
  (idx.zip weights).map fun p => (p.2 * o[p.1]?.getD 0) % r

/-- An available candidate passes if it agrees with at least half of the supplied labels. -/
def validateCandidateWords (r : ℕ) (A : KernelRows) (o : List ℕ) (result : Option (List ℕ)) :
    Bool :=
  match result with
  | none => false
  | some s =>
    decide (A.length ≤ 2 * ((mulModVector r A s).zip o).countP fun p => p.1 == p.2)

/-- Computing the trial matrix takes polynomial time with binary indices and residues. -/
theorem computableInPolyTime_trialRowsWords :
    ComputableInPolyTime
      (fun x : (ℕ × KernelRows) × (List ℕ × List ℕ) => trialRowsWords x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encNat encKernelRows) (encProd encKernelRow encKernelRow)) encKernelRows := by
  polytime [trialRowsWords]

/-- Computing the trial labels takes polynomial time with binary indices and residues. -/
theorem computableInPolyTime_trialLabelsWords :
    ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List ℕ × List ℕ) => trialLabelsWords x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encNat encKernelRow) (encProd encKernelRow encKernelRow)) encKernelRow := by
  polytime [trialLabelsWords]

/-- Candidate checking examines the whole input in polynomial time. -/
theorem computableInPolyTime_validateCandidateWords :
    ComputableInPolyTime
      (fun x : ((ℕ × KernelRows) × List ℕ) × Option (List ℕ) =>
        validateCandidateWords x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd encNat encKernelRows) encKernelRow)
        (encSilentOption encKernelRow)) encBool := by
  let encData := encProd (encProd encNat encKernelRows) encKernelRow
  let encIn := encProd encData (encSilentOption encKernelRow)
  have hdata := fst encData encKernelRow
  have hpredictions := computableInPolyTime_mulModVector.comp
    (hdata.fst'.prod (snd encData encKernelRow))
  have hzip := (zip encNat encNat).comp (hpredictions.prod hdata.snd')
  have hcount := countPWithInput hzip (test := fun _ p => p.1 == p.2) (by polytime)
  have hlength := (length_list encKernelRow).comp hdata.fst'.snd'
  have hcheck := unary_le.comp (hlength.prod (unary_mul' (const 2) hcount))
  have hsome := hcheck.comp ((fst encIn encKernelRow).fst'.prod (snd encIn encKernelRow))
  exact (optionElimWithInput (snd encData (encSilentOption encKernelRow)) (const false)
      (body := fun x s => decide (x.1.1.2.length ≤ 2 *
        ((mulModVector x.1.1.1 x.1.1.2 s).zip x.1.2).countP fun p => p.1 == p.2)) hsome).of_enc_eq
    (fun x => by cases x.2 <;> rfl)

/-- The binary trial rows encode the corresponding field matrix. -/
theorem trialRowsWords_words {r m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod r)) (idx : Fin d ↪ Fin m) (weights : Fin d → ZMod r) :
    trialRowsWords r (kernelMatrixWords A) (List.ofFn fun i => (idx i).val) (kernelRowWord weights) =
      kernelMatrixWords (trialMatrix A idx weights) := by
  simp only [trialRowsWords, kernelRowWord, zip_ofFn_words, List.map_ofFn, Function.comp_def,
    ← List.getD_eq_getElem?_getD]
  unfold kernelMatrixWords
  apply congrArg List.ofFn
  funext i
  change ((kernelMatrixWords A).getD (idx i) []).map (fun x => ((weights i).val * x) % r) =
    kernelRowWord (trialMatrix A idx weights i)
  rw [kernelMatrixWords_getD A (idx i)]
  simp only [kernelRowWord, List.map_ofFn, Function.comp_def, trialMatrix, Matrix.of_apply, ZMod.val_mul]

/-- The binary trial labels encode the corresponding field labels. -/
theorem trialLabelsWords_words {r m d : ℕ}
    (o : Fin m → ZMod r) (idx : Fin d ↪ Fin m) (weights : Fin d → ZMod r) :
    trialLabelsWords r (kernelRowWord o) (List.ofFn fun i => (idx i).val) (kernelRowWord weights) =
      kernelRowWord (trialLabels o idx weights) := by
  simp only [trialLabelsWords, kernelRowWord, zip_ofFn_words, List.map_ofFn, Function.comp_def,
    ← List.getD_eq_getElem?_getD]
  apply congrArg List.ofFn
  funext i
  change ((weights i).val * (kernelRowWord o).getD (idx i) 0) % r =
    (trialLabels o idx weights i).val
  rw [kernelRowWord_getD o (idx i), trialLabels, ZMod.val_mul]

/-- Optional-candidate validation agrees with the streaming field computation. -/
theorem validateCandidateWords_words {r m n : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) (ZMod r)) (o : Fin m → ZMod r)
    (result : Option (Fin n → ZMod r)) :
    validateCandidateWords r (kernelMatrixWords A) (kernelRowWord o) (result.map kernelRowWord) =
      Lib.AmpSize.validateTrial A o result := by
  cases result with
  | none => rfl
  | some s =>
    simp only [Option.map_some, validateCandidateWords, Lib.AmpSize.validateTrial, mulModVector_words]
    simp only [kernelMatrixWords, List.length_ofFn, kernelRowWord, zip_ofFn_words,
      List.countP_ofFn, beq_iff_eq, (ZMod.val_injective r).eq_iff]
    rfl

end LevelledHE.Lib.AmpSizeAlt

end
