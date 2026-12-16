module

public import LevelledHE.Lib.AmpSize.SupportCount
public import LevelledHE.Lib.AmpSizeAlt.AmplifierPrepareTime
public import LevelledHE.Lib.AmpSizeAlt.CoordinateLoop
public import LevelledHE.Lib.AmpSizeAlt.TrialFinishTime
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Probability.PMF.Bind

/-! A streaming trial on numeric words and its exact Boolean validation law. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Probability
open Turing.MultiTapeTM
open LevelledHE.Lib.AmpSizeAlt

/-- Small pre-trial state, carrying the reference count, header and topped-up instance. -/
abbrev TrialSmall := ℕ × AmplifierPreparationData

abbrev encTrialSmall : TrialSmall ↪ List Bool := encProd encNat encAmplifierPreparationData

/-- Small state retained until the trial is resolved. -/
abbrev TrialResumeSmall := TrialSmall × Option TrialPrepOutput

abbrev encTrialResumeSmall : TrialResumeSmall ↪ List Bool :=
  encProd encTrialSmall (encSilentOption encTrialPrepOutput)

abbrev TrialResumeInput := TrialResumeSmall × AdvContext
abbrev encTrialResumeInput : TrialResumeInput ↪ List Bool := encProd encTrialResumeSmall encAdvContext

/-- Prepare a single trial and retain the original state needed for validation. -/
noncomputable def trialPrepareWords (p : TrialSmall) : ProbComp TrialResumeSmall :=
  (fun prep => (p, prep)) <$>
    cappedTrialPreparedWords (p.2.2.1.getD 0 0) p.2.1 p.2.2.2.1 p.2.2.2.2

theorem isPPTOn_trialPrepareWords : IsPPTOn encTrialSmall encTrialResumeSmall trialPrepareWords := by
  let prepare (p : TrialSmall) : TrialPrepInput :=
    ((p.2.2.1.getD 0 0, p.2.1), p.2.2.2.1, p.2.2.2.2)
  have hp : ComputableInPolyTime prepare encTrialSmall encTrialPrepInput := by
    polytime [prepare, encTrialSmall, encAmplifierPreparationData, encTrialPrepInput]
  exact (isPPTOn_cappedTrialPreparedWords.preprocess hp).keep_input

/-- Extract the dimension and retained data for the coordinate-count loop. -/
def trialCollectInput (p : TrialResumeInput) : ℕ × SupportCountContext :=
  let (_, n, header, _, _) := p.1.1
  let gy := (p.1.2.getD (([], []), ([], []))).2
  (4 * n + 1, (((header.getD 2 0, header.getD 0 0, n), gy), p.2))

/-- The coordinate vector is tabulated in the order in which the support experiments run. -/
noncomputable def trialCollectCounts (D : AdvisedTest) (p : TrialResumeInput) : ProbComp (List ℕ) :=
  collectCounts (indexedSupportCount D) (trialCollectInput p)

/-- Gather the inputs for the two checked solves and the final candidate validation. -/
def trialFinishInput (p : TrialResumeSmall × List ℕ) : TrialFinishInput :=
  let (ref, n, header, A, oTop) := p.1.1
  (((header.getD 0 0, n), (header.getD 4 0, ref)),
    ((p.2, p.1.2.getD (([], []), ([], []))), (A, oTop)))

/-- Run deterministic trial resolution on its numeric input. -/
def finishTrialInput (x : TrialFinishInput) : Bool :=
  trialFinishWords x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2

/-- Reject an unsuccessful preparation. A successful preparation collects the support counts
and immediately validates the candidate from this trial. -/
noncomputable def resumeTrialWords (D : AdvisedTest) (p : TrialResumeInput) : ProbComp Bool :=
  if p.1.2.isSome then
    (fun counts => finishTrialInput (trialFinishInput (p.1, counts))) <$> trialCollectCounts D p
  else pure false

/-- One numeric trial, including immediate validation of its candidate. -/
noncomputable def trialWords (D : AdvisedTest) (p : PreparedAmplifierInput) : ProbComp Bool :=
  trialPrepareWords p.1 >>= fun q => resumeTrialWords D (q, p.2)

/-- A numeric trial produces the same validation bit as its typed streaming version. -/
theorem eval_trialWords (D : AdvisedTest) {r n : ℕ} [Fact r.Prime] (hr : 2 ≤ r)
    (reps trials threshold cutoff ref k : ℕ) (a : List Bool)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (oTop : Fin (ampSamples n) → ZMod r) :
    (trialWords D ((ref, amplifierDataWords r n reps trials threshold cutoff A oTop), (k, a))).eval =
      ((validateTrial A oTop) <$>
        streamingTrial r n (ampSamples n) reps threshold hr (prefixProgram D r n k a)
          trialLeftKernelBasis ref A oTop).eval := by
  let small : TrialSmall := (ref, amplifierDataWords r n reps trials threshold cutoff A oTop)
  have hprep :
      trialPrepareWords small = (fun prep => (small, prep)) <$>
        cappedTrialPreparedWords r n (kernelMatrixWords A) (kernelRowWord oTop) := rfl
  change (trialWords D (small, (k, a))).eval = _
  rw [trialWords, hprep, streamingTrial_eq_cappedTrialPrepared, bind_map_left, map_bind,
    ProbComp.eval_bind, ProbComp.eval_bind, eval_cappedTrialPreparedWords r n (ampSamples n) hr A oTop,
    PMF.bind_map]
  apply PMF.bind_congr_on_support
  intro prep hp
  cases prep with
  | none => rfl
  | some t =>
    have hRank := fullColumnRank_of_mem_cappedTrialPrepared hr trialLeftKernelBasis A oTop hp
    rcases t with ⟨⟨At, ot⟩, G, y⟩
    simp only [Option.map_some, resumeTrialWords, Option.isSome_some, ↓reduceIte, trialCollectCounts,
      Functor.map_map, ProbComp.eval_map, streamingSupportTest, Function.comp_def]
    have hpi :
        ProbComp.eval (OracleComp.pi (fun i : Fin (4 * n + 1) => indexedSupportCount D
          (i.val, (((reps, r, n), kernelMatrixWords G, kernelRowWord y), (k, a))))) =
        ProbComp.eval (OracleComp.pi fun i : Fin (4 * n + 1) =>
          countSuccesses reps (cappedSupportRun r n (prefixProgram D r n k a) G y i)) :=
      ProbComp.eval_pi_congr (fun i => eval_indexedSupportCount D reps k a G y i)
    change PMF.map _ ((collectCounts (indexedSupportCount D)
      (4 * n + 1, (((reps, r, n), kernelMatrixWords G, kernelRowWord y), (k, a)))).eval) = _
    rw [eval_collectCounts, PMF.map_comp, hpi]
    congr 1
    funext counts
    exact trialFinishWords_words threshold ref counts ((At, ot), (G, y)) A oTop hRank

end LevelledHE.Lib.AmpSize

end
