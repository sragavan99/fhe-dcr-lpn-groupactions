module

public import LevelledHE.Lib.AmpSizeAlt.SupportDecodeTime
public import LevelledHE.Lib.AmpSizeAlt.TrialPrepTimeAgreement
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-! Support decoding, the trial solve, and validation on the original labels. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open LevelledHE.Lib.AmpSize
open scoped Matrix

/-- The modulus and dimension, the threshold and reference count, the coordinate counts and
prepared trial, and the original matrix and topped-up labels. -/
abbrev TrialFinishInput :=
  ((ℕ × ℕ) × (ℕ × ℕ)) × ((List ℕ × TrialPrepOutput) × (KernelRows × List ℕ))

abbrev encTrialFinishInput : TrialFinishInput ↪ List Bool :=
  encProd (encProd (encProd encNat encUnary) (encProd encNat encNat))
    (encProd (encProd encKernelRow encTrialPrepOutput) (encProd encKernelRows encKernelRow))

/-- Decode the support estimate, solve for a candidate when decoding succeeds, and validate the
candidate against the original matrix and topped-up labels. -/
def trialFinishWords (r n threshold ref : ℕ) (counts : List ℕ) (prep : TrialPrepOutput)
    (A : KernelRows) (oTop : List ℕ) : Bool :=
  let f := supportDecodeWords r n threshold ref counts prep.2.1 prep.2.2
  let s := f.elim none fun word => checkedSolveMod r n prep.1.1 (subModVector r prep.1.2 word)
  validateCandidateWords r A oTop s

/-- Finishing a trial has a uniform deterministic polynomial-time machine. -/
theorem computableInPolyTime_trialFinishWords :
    ComputableInPolyTime (fun x : TrialFinishInput =>
      trialFinishWords x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
      encTrialFinishInput encBool := by
  let encParams := encProd (encProd encNat encUnary) (encProd encNat encNat)
  let encData := encProd (encProd encKernelRow encTrialPrepOutput) (encProd encKernelRows encKernelRow)
  have hp := fst encParams encData
  have hd := snd encParams encData
  have hprep := hd.fst'.snd'
  have hdecode : ComputableInPolyTime (fun x : TrialFinishInput =>
      supportDecodeWords x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2.2.1 x.2.1.2.2.2)
      encTrialFinishInput (encSilentOption encKernelRow) :=
    computableInPolyTime_supportDecodeWords.comp
      (hp.fst'.prod (hp.snd'.fst'.prod (hp.snd'.snd'.prod (hd.fst'.fst'.prod hprep.snd'))))
  have hpre := fst encTrialFinishInput encKernelRow
  have hps := hp.fst'.comp hpre
  have hweighted := hprep.fst'.comp hpre
  have hsub := computableInPolyTime_subModVector.comp
    ((hps.fst'.prod hweighted.snd').prod (snd encTrialFinishInput encKernelRow))
  have hsolve : ComputableInPolyTime (fun p : TrialFinishInput × List ℕ =>
      checkedSolveMod p.1.1.1.1 p.1.1.1.2 p.1.2.1.2.1.1 (subModVector p.1.1.1.1 p.1.2.1.2.1.2 p.2))
      (encProd encTrialFinishInput encKernelRow) (encSilentOption encKernelRow) := by
    apply computableInPolyTime_checkedSolveMod.comp
      (g := fun p : TrialFinishInput × List ℕ => (((p.1.1.1.1, p.1.1.1.2), p.1.2.1.2.1.1),
        subModVector p.1.1.1.1 p.1.2.1.2.1.2 p.2))
    exact (hps.prod hweighted.fst').prod hsub
  have hcandidate := optionElimWithInput (encA := encTrialFinishInput) (encB := encKernelRow)
    (encC := encSilentOption encKernelRow)
    (body := fun x f => checkedSolveMod x.1.1.1 x.1.1.2 x.2.1.2.1.1
      (subModVector x.1.1.1 x.2.1.2.1.2 f)) hdecode (const none) hsolve
  exact computableInPolyTime_validateCandidateWords.comp
    (((hp.fst'.fst'.prod hd.snd'.fst').prod hd.snd'.snd').prod hcandidate)

/-- The binary program gives the same decision as the typed support decode, solve and validation. -/
theorem trialFinishWords_words {r n m : ℕ} [Fact r.Prime] (threshold ref : ℕ)
    (counts : Fin (4 * n + 1) → ℕ) (prep : TrialPrepResult r n)
    (A : Matrix (Fin m) (Fin n) (ZMod r)) (oTop : Fin m → ZMod r) (hRank : n ≤ prep.1.1.rank) :
    trialFinishWords r n threshold ref (List.ofFn counts) (trialPrepOutputWords prep)
        (kernelMatrixWords A) (kernelRowWord oTop) =
      validateTrial A oTop
        (trialCandidate prep.1.1 prep.1.2
          (supportTestDecode prep.2.1 prep.2.2 (supportFromNatCounts threshold ref counts))) := by
  let _ : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  simp only [trialFinishWords, trialPrepOutputWords, supportDecodeWords_eq, trialCandidate_eq_checkedSolve
    prep.1.1 prep.1.2 hRank]
  cases supportTestDecode prep.2.1 prep.2.2 (supportFromNatCounts threshold ref counts) with
  | none => rfl
  | some f =>
    simp only [Option.map_some, Option.elim_some, Option.bind_some, subModVector_words, checkedSolveMod_words,
      validateCandidateWords_words]

/-- Every successful preparation has a trial matrix with full column rank. -/
theorem fullColumnRank_of_mem_cappedTrialPrepared {r n m : ℕ} (hr : 2 ≤ r)
    (basis : AmpTrialBasis r n) (A : Matrix (Fin m) (Fin n) (ZMod r)) (oTop : Fin m → ZMod r)
    {prep : TrialPrepResult r n}
    (h : some prep ∈ (cappedTrialPrepared r n m hr basis A oTop).eval.support) :
    n ≤ prep.1.1.rank := by
  unfold cappedTrialPrepared at h
  split at h
  · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨draw, _, h⟩ := h
    unfold cappedTrialPreparedRows at h
    split at h
    · simp [ProbComp.eval_pure] at h
    · rename_i hrank
      rw [ProbComp.eval_map, PMF.mem_support_map_iff] at h
      obtain ⟨G, _, hG⟩ := h
      have hp : prep = ((trialMatrix A draw.1 draw.2, trialLabels oTop draw.1 draw.2),
          (G, G *ᵥ trialLabels oTop draw.1 draw.2)) := (Option.some.inj hG).symm
      rw [hp]
      exact Nat.le_of_not_gt hrank
  · simp [ProbComp.eval_pure] at h

end LevelledHE.Lib.AmpSizeAlt

end
