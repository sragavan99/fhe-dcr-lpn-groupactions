module

public import LevelledHE.Lib.AmpSize.Experiments
public import LevelledHE.Lib.AmpSizeAlt.InputTime
public import LevelledHE.Lib.AmpSizeAlt.TopUpTime
import CslibFrontier.Tactic.PolyTime

/-! Prepare the shared reference count and topped-up label vector for all amplifier trials. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open LevelledHE.Lib.AmpSize
open scoped Matrix

abbrev AmplifierPreparationData := ℕ × List ℕ × KernelRows × List ℕ

abbrev encAmplifierPreparationData : AmplifierPreparationData ↪ List Bool :=
  encProd encUnary (encProd (encList encNat) (encProd encKernelRows encKernelRow))

abbrev PreparedAmplifierInput := (ℕ × AmplifierPreparationData) × AdvContext

abbrev encPreparedAmplifierInput : PreparedAmplifierInput ↪ List Bool :=
  encProd (encProd encNat encAmplifierPreparationData) encAdvContext

/-- The numeric header, matrix and labels corresponding to a well-formed amplifier input. -/
def amplifierDataWords (r n reps trials threshold cutoff : ℕ)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) :
    AmplifierPreparationData :=
  (n, [r, ampSamples n, reps, trials, threshold, cutoff], kernelMatrixWords A, kernelRowWord o)

/-- Draw all top-up noise once and keep the remaining amplifier fields. -/
noncomputable def topUpAmplifierData (x : AmplifierPreparationData) : ProbComp AmplifierPreparationData :=
  (fun oTop => (x.1, x.2.1, x.2.2.1, oTop)) <$>
    cappedTopUpLabelsWords (x.2.1.getD 0 0) x.1 (x.2.1.getD 5 0) x.2.2.2

theorem isPPTOn_topUpAmplifierData :
    IsPPTOn encAmplifierPreparationData encAmplifierPreparationData topUpAmplifierData := by
  let prepare (x : AmplifierPreparationData) : TopUpLabelsInput :=
    ((x.2.1.getD 0 0, x.1, x.2.1.getD 5 0), x.2.2.2)
  let finish (p : AmplifierPreparationData × List ℕ) : AmplifierPreparationData :=
    (p.1.1, p.1.2.1, p.1.2.2.1, p.2)
  have hp : ComputableInPolyTime prepare encAmplifierPreparationData encTopUpLabelsInput := by
    polytime [prepare, encAmplifierPreparationData, encTopUpLabelsInput]
  have hf : ComputableInPolyTime finish (encProd encAmplifierPreparationData encKernelRow)
      encAmplifierPreparationData := by polytime [finish, encAmplifierPreparationData]
  exact (isPPTOn_cappedTopUpLabelsWords.preprocess hp).map_with hf

theorem eval_topUpAmplifierData (r n reps trials threshold cutoff : ℕ) [NeZero r]
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) :
    (topUpAmplifierData (amplifierDataWords r n reps trials threshold cutoff A o)).eval =
      ((cappedTopUpVector r n cutoff (ampSamples n)).eval.map
        (fun e => amplifierDataWords r n reps trials threshold cutoff A (o + e))) := by
  unfold topUpAmplifierData amplifierDataWords
  change ((fun oTop => (n, [r, ampSamples n, reps, trials, threshold, cutoff],
    kernelMatrixWords A, oTop)) <$> cappedTopUpLabelsWords r n cutoff (kernelRowWord o)).eval = _
  rw [ProbComp.eval_map, eval_cappedTopUpLabelsWords]
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]

/-- The binary repetition count and the parameters used by the reference sampler. -/
def amplifierReferenceParameters (x : AmplifierPreparationData) : ℕ × ReferenceParameters :=
  (x.2.1.getD 2 0, x.2.1.getD 0 0, x.1)

/-- Form the state consumed by the trials, retaining the original adversary input. -/
noncomputable def prepareAmplifierWords (D : AdvisedTest) (x : DecodedAmplifierInput) :
    ProbComp PreparedAmplifierInput := do
  let topped ← topUpAmplifierData x.1
  let refParams := amplifierReferenceParameters topped
  let ref ← countSuccesses refParams.1 (drawAndCall D cappedReferenceWords (refParams.2, x.2))
  pure ((ref, topped), x.2)

/-- On typed input the pre-trial state uses one topped-up label vector and one reference count. -/
theorem eval_prepareAmplifierWords (D : AdvisedTest) (r n reps trials threshold cutoff k : ℕ)
    [NeZero r] (a : List Bool) (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r))
    (o : Fin (ampSamples n) → ZMod r) :
    (prepareAmplifierWords D (amplifierDataWords r n reps trials threshold cutoff A o, (k, a))).eval =
      (do
        let e ← cappedTopUpVector r n cutoff (ampSamples n)
        let ref ← countSuccesses reps (cappedReferenceRun r n (prefixProgram D r n k a))
        pure ((ref, amplifierDataWords r n reps trials threshold cutoff A (o + e)), (k, a))).eval := by
  simp only [prepareAmplifierWords, ProbComp.eval_bind, eval_topUpAmplifierData,
    PMF.bind_map, Function.comp_def]
  congr 1
  funext e
  have hparams : amplifierReferenceParameters
      (amplifierDataWords r n reps trials threshold cutoff A (o + e)) = (reps, r, n) := rfl
  rw [hparams]
  simp only [countSuccesses_eq_map_pi, ProbComp.eval_map]
  rw [ProbComp.eval_pi_congr (fun _ => eval_referenceWords r n D k a)]

end LevelledHE.Lib.AmpSizeAlt

end
