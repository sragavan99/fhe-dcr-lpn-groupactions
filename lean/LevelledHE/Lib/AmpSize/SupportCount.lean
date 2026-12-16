module

public import LevelledHE.Lib.AmpSize.CountPhases
import CslibFrontier.Tactic.Degree

/-! One binary support count, addressed by its coordinate. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Probability
open Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open LevelledHE.Lib.AmpSizeAlt

/-- Shared data for the support counts. Store repetitions and modulus in binary and dimension in
unary, then the kernel basis and syndrome, followed by the adversary's input context. -/
abbrev SupportCountContext := ((ℕ × (ℕ × ℕ)) × PrefixWords) × AdvContext

abbrev encSupportCountContext : SupportCountContext ↪ List Bool :=
  encProd (encProd (encProd encNat (encProd encNat encUnary)) encPrefixWords) encAdvContext

/-- Insert the coordinate into the experiment parameters. -/
def supportCountInput (a : ℕ × SupportCountContext) :
    ℕ × (SupportParameters × AdvContext) :=
  let (i, (((reps, r, n), G, y), adv)) := a
  (reps, ((r, n, i), G, y), adv)

/-- Count the accepting runs of the support experiment for the indicated coordinate. -/
noncomputable def indexedSupportCount (D : AdvisedTest) (a : ℕ × SupportCountContext) :
    ProbComp ℕ :=
  experimentCount D cappedSupportWords (supportCountInput a)

theorem indexedSupportCount_support_le (D : AdvisedTest) (a : ℕ × SupportCountContext) {x : ℕ}
    (hx : x ∈ (indexedSupportCount D a).eval.support) : x ≤ a.2.1.1.1 :=
  countSuccesses_support_le _ _ hx

theorem eval_indexedSupportCount (D : AdvisedTest) {r n : ℕ} [Fact r.Prime] (reps k : ℕ)
    (a : List Bool) (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
    (y : Fin (3 * n + 1) → ZMod r) (i : Fin (4 * n + 1)) :
    (indexedSupportCount D (i.val, (((reps, r, n), kernelMatrixWords G, kernelRowWord y),
      (k, a)))).eval =
      (countSuccesses reps (cappedSupportRun r n (prefixProgram D r n k a) G y i)).eval := by
  exact eval_countSuccesses_congr reps (eval_supportWords r n D k a G y i)

/-- The clock uses the indexed request's supported advised calls. -/
noncomputable def indexedSupportClock (D : AdvisedTest) (p : SupportParameters → ℕ) (C₁ C₂ : ℕ)
    (a : ℕ × SupportCountContext) : ℕ :=
  let b := supportCountInput a
  C₂ * ((encProd encNat encSupportCountContext a).length + C₁ * ((b.1 + 1) *
    (p b.2.1 + (encNat b.1).length + (encAdvContext b.2.2).length +
     supportClock (cappedSupportWords b.2.1) (fun x => D.time (advisedPrefixInput (x, b.2.2))) + 1)) + 1)

theorem exists_tidy_indexedSupportCount (D : AdvisedTest) :
    ∃ (p : SupportParameters → ℕ) (C₁ C₂ : ℕ),
      PolyBounded (fun b => (encSupportParameters b).length) p ∧
      ComputesTidilyInTimeOn (Operation := Empty) (encProd encNat encSupportCountContext) encNat
        (indexedSupportClock D p C₁ C₂) (fun a => ProbOracleComp.sample (indexedSupportCount D a)) := by
  obtain ⟨p, C₁, hp, h⟩ := exists_tidy_experimentCount D isPPTOn_cappedSupportWords
  have harg : ComputableInDegree supportCountInput (encProd encNat encSupportCountContext)
      (encExperimentCountInput encSupportParameters) 1 1 := by
    let enc := encProd encNat encSupportCountContext
    let er := encProd encNat (encProd encNat encUnary)
    let ec := encProd er encPrefixWords
    have hi := ComputableInDegree.fst encNat encSupportCountContext
    have hs := ComputableInDegree.snd encNat (encProd ec encAdvContext)
    have hparam := hs.fst'.fst'
    have hn := hparam.snd'.snd'
    have hr := hparam.snd'.fst'
    have hb := hparam.fst'
    exact hb.prod (((hr.prod (hn.prod hi)).prod hs.fst'.snd').prod hs.snd')
  obtain ⟨C₂, h₂⟩ := exists_tidy_preprocess_inO h (ComputableInO.of_linear harg)
  exact ⟨p, C₁, C₂, hp, h₂⟩

end LevelledHE.Lib.AmpSize

end
