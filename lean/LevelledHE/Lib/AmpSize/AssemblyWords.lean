module

public import LevelledHE.Lib.AmpSize.TrialWords
import CslibFrontier.Languages.Probabilistic.Iteration.Chain
import CslibFrontier.Tactic.PolyTime

/-! The entire amplifier on numeric words and its exact typed law. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open LevelledHE.Lib.AmpSizeAlt

/-- Read the binary number of trials from the prepared amplifier's header. -/
def trialNumber (p : TrialSmall) : ℕ :=
  p.2.2.1.getD 3 0

/-- Repeat trials with a single retained validation bit. -/
noncomputable def trialLoopWords (D : AdvisedTest) (p : PreparedAmplifierInput) : ProbComp Bool :=
  OracleComp.iterate (trialNumber p.1) (fun state => (fun b => state || b) <$> trialWords D p) false

/-- The fixed amplifier on advised inputs, including its total numeric decoder. -/
noncomputable def amplifierWords (D : AdvisedTest) (x : (ℕ × List Bool) × List Bool) : ProbComp Bool :=
  prepareAmplifierWords D (decodeAmplifierInput x) >>= trialLoopWords D

theorem eval_trialLoopWords (D : AdvisedTest) {r n : ℕ} [Fact r.Prime] (hr : 2 ≤ r)
    (reps trials threshold cutoff ref k : ℕ) (a : List Bool)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (oTop : Fin (ampSamples n) → ZMod r) :
    (trialLoopWords D ((ref, amplifierDataWords r n reps trials threshold cutoff A oTop), (k, a))).eval =
      (anyTrial trials
        (streamingTrial r n (ampSamples n) reps threshold hr (prefixProgram D r n k a)
          trialLeftKernelBasis ref A oTop) (validateTrial A oTop)).eval := by
  let x := ((ref, amplifierDataWords r n reps trials threshold cutoff A oTop), (k, a))
  change ProbComp.eval (OracleComp.iterate trials (fun b => (fun v => b || v) <$> trialWords D x) false) =
    ProbComp.eval (OracleComp.iterate trials (fun b => (fun v => b || validateTrial A oTop v) <$>
      streamingTrial r n (ampSamples n) reps threshold hr (prefixProgram D r n k a)
        trialLeftKernelBasis ref A oTop) false)
  apply ProbComp.eval_iterate_congr
  intro state
  simp only [ProbComp.eval_map, x, eval_trialWords D hr, PMF.map_comp, Function.comp_def]

/-- The numeric amplifier has precisely the capped amplifier's streaming law on encoded inputs. -/
theorem eval_amplifierWords (D : AdvisedTest) {r n : ℕ} [Fact r.Prime] (hr : 2 ≤ r)
    (reps trials threshold cutoff k : ℕ) (a : List Bool)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) :
    (amplifierWords D ((n, encodeAmplifierAdvice r (ampSamples n) reps trials threshold cutoff k a),
      encLPNInput r (ampSamples n) n (A, o))).eval =
    (streamingAmplifier r n reps trials threshold cutoff hr (prefixProgram D r n k a)
      trialLeftKernelBasis A o).eval := by
  rw [amplifierWords, decodeAmplifierInput_encode]
  change (prepareAmplifierWords D (amplifierDataWords r n reps trials threshold cutoff A o, (k, a))
    >>= trialLoopWords D).eval = _
  rw [ProbComp.eval_bind, eval_prepareAmplifierWords]
  simp only [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind,
    streamingAmplifier]
  congr 1
  funext e
  congr 1
  funext ref
  exact eval_trialLoopWords D hr reps trials threshold cutoff ref k a A (o + e)

/-- Whenever preparation starts from an encoded instance, every supported pre-trial state has
typed topped-up labels and an accepting-run count no larger than the repetition budget. -/
theorem support_prepareAmplifierWords (D : AdvisedTest) {r n : ℕ} [NeZero r]
    (reps trials threshold cutoff k : ℕ) (a : List Bool)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r)
    {p : PreparedAmplifierInput}
    (hp : p ∈ (prepareAmplifierWords D (amplifierDataWords r n reps trials threshold cutoff A o,
      (k, a))).eval.support) :
    ∃ (ref : ℕ) (oTop : Fin (ampSamples n) → ZMod r), ref ≤ reps ∧
      p = ((ref, amplifierDataWords r n reps trials threshold cutoff A oTop), (k, a)) := by
  rw [eval_prepareAmplifierWords] at hp
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hp
  obtain ⟨e, _, ref, href, rfl⟩ := hp
  exact ⟨ref, o + e, countSuccesses_support_le reps _ href, rfl⟩

/-- Pack a zero validation bit next to the binary trial count. -/
def trialLoopStart (p : PreparedAmplifierInput) : ℕ × (Bool × PreparedAmplifierInput) :=
  (trialNumber p.1, false, p)

/-- Initialize and run the binary trial loop. The trial number is parsed in the small state,
while the adversary input is charged only for its copy. -/
theorem exists_tidy_trialLoopWords (D : AdvisedTest) {t : PreparedAmplifierInput → ℕ}
    (h : ComputesTidilyInTimeOn (Operation := Empty) encPreparedAmplifierInput encBool t
      (fun p => ProbOracleComp.sample (trialWords D p))) :
    ∃ (q : TrialSmall → ℕ) (C : ℕ), PolyBounded (fun p => (encTrialSmall p).length) q ∧
      ComputesTidilyInTimeOn (Operation := Empty) encPreparedAmplifierInput encBool
        (fun p => C * (q p.1 + (encAdvContext p.2).length + ((trialNumber p.1 + 1) *
          (t p + 2 * (encNat (trialNumber p.1)).length + (encPreparedAmplifierInput p).length + 5)) + 1))
        (fun p => ProbOracleComp.sample (trialLoopWords D p)) := by
  obtain ⟨c, hc⟩ := exists_tidy_anyTrial h
  let pair (p : TrialSmall) := (trialNumber p, p)
  let e := encProd (encProd encNat encTrialSmall) encAdvContext
  have hp : ComputableInPolyTime pair encTrialSmall (encProd encNat encTrialSmall) := by
    polytime [pair, trialNumber, encTrialSmall, encAmplifierPreparationData]
  obtain ⟨q, hq, hprep⟩ := exists_inO_map_left (ec := encAdvContext) hp
  let pack (p : (ℕ × TrialSmall) × AdvContext) : ℕ × (Bool × PreparedAmplifierInput) :=
    (p.1.1, false, (p.1.2, p.2))
  have hpack : ComputableInDegree pack e (repeatEncoding encBool encPreparedAmplifierInput) 1 1 := by
    have hl := ComputableInDegree.fst (encProd encNat encTrialSmall) encAdvContext
    have hr := ComputableInDegree.snd (encProd encNat encTrialSmall) encAdvContext
    exact hl.fst'.prod ((ComputableInDegree.const false).prod (hl.snd'.prod hr))
  have hstart := (ComputableInO.of_linear hpack).comp_linear hprep
  obtain ⟨c', hc'⟩ := exists_tidy_preprocess_inO (f := trialLoopStart) hc hstart
  have hprogram (p : PreparedAmplifierInput) :
      ProbOracleComp.sample (spec := fun _ : Empty × List Bool => List Bool) (trialLoopWords D p) =
      OracleComp.iterate (trialLoopStart p).1
        (fun x => (fun b => x || b) <$> ProbOracleComp.sample (trialWords D (trialLoopStart p).2.2))
        (trialLoopStart p).2.1 := by
    rw [trialLoopWords, sample_iterate]
    simp only [ProbOracleComp.sample_map, trialLoopStart]
  simp_rw [← hprogram] at hc'
  refine ⟨q, c' * (c + 1), hq, hc'.mono fun p => ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  let B := q p.1 + (encAdvContext p.2).length
  let W := (trialNumber p.1 + 1) * (t p + 2 * (encNat (trialNumber p.1)).length +
    (encPreparedAmplifierInput p).length + 5)
  change B + c * W + 1 ≤ (c + 1) * (B + W + 1)
  have h := Nat.mul_le_mul_left c (show W ≤ B + W + 1 by omega)
  rw [Nat.add_mul, Nat.one_mul]
  omega

end LevelledHE.Lib.AmpSize

end
