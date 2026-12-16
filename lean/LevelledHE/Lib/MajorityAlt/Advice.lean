module

public import LevelledHE.Lib.MajorityAlt.Preprocessing
import LevelledHE.Lib.AmpSize.ClosedTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords

@[expose] public section

namespace LevelledHE.Lib.MajorityAlt

open Cslib Cslib.Crypto Cslib.Probability
open Turing Turing.MultiTapeTM Turing.MultiTapePTM Turing.MultiTapePTM.Internal.Oracle

abbrev AdviceContext := ℕ × List Bool
abbrev encAdviceContext : AdviceContext ↪ List Bool := encProd encUnary encBits
abbrev AdviceInput := AdviceContext × List Bool

/-- Separate the parameter and instance word from the advice context. -/
def cycleRequestOf (a : AdviceInput) : CycleRequest := (a.1.1, a.2)

private theorem cycleRequestOf_linear :
    ComputableInDegree cycleRequestOf encAdvisedInput encCycleRequest 1 1 :=
  ((ComputableInDegree.fst encAdviceContext encBits).fst').prod
    (ComputableInDegree.snd encAdviceContext encBits)

/-- The sampler reads the parameter and short word, and the linear formatting phases handle advice. -/
noncomputable def prepareWithAdvice {β γ : Type} (decorate : AdviceContext × β → γ)
    (draw : CycleRequest → ProbComp β) (a : AdviceInput) : ProbComp γ :=
  (fun b => decorate (a.1, b)) <$> draw (cycleRequestOf a)

/-- The advice coefficient depends only on the deterministic framing and formatting pass.
The sampler may use an arbitrary tame machine with any supported clock. -/
theorem exists_prepareWithAdvice_time {β γ : Type} {em : β ↪ List Bool} {eo : γ ↪ List Bool}
    {decorate : AdviceContext × β → γ}
    (hdecorate : ComputableInDegree decorate (encProd encAdviceContext em) eo 1 1) :
    ∃ c : ℕ, ∀ {draw : CycleRequest → ProbComp β} {t : CycleRequest → ℕ},
      ComputesTidilyInTimeOn (Operation := Empty) encCycleRequest em t
        (fun a => ProbOracleComp.sample (draw a)) →
      ComputesInTimeOn encAdvisedInput eo
        (fun a => c * ((encAdvisedInput a).length + (encAdviceContext a.1).length +
          t (cycleRequestOf a) + 1))
        (prepareWithAdvice decorate draw) := by
  have hcopy : ComputableInDegree (fun a : AdviceInput => delimit (encAdviceContext a.1))
      encAdvisedInput encBits 1 1 :=
    (ComputableInDegree.of_delimit (encIn := encAdviceContext) (encMid := encBits)
      (f := fun b => delimit (encAdviceContext b)) (fun _ => rfl)).comp
      (ComputableInDegree.fst encAdviceContext encBits)
  obtain ⟨cp, hp⟩ := AmpSize.exists_tidy_pure_of_inO (Op := Empty)
    (ComputableInO.of_linear cycleRequestOf_linear)
  obtain ⟨cf, hf⟩ := AmpSize.exists_tidy_pure_of_inO (Op := Empty)
    (ComputableInO.of_linear hcopy)
  obtain ⟨ce, he⟩ := AmpSize.exists_tidy_pure_of_inO (Op := Empty)
    (ComputableInO.of_linear hdecorate)
  refine ⟨25 * cp + 5 * cf + 2 * ce + 59, ?_⟩
  intro draw t hd
  let T (a : AdviceInput) := t (cycleRequestOf a)
  let L (a : AdviceInput) := (encAdvisedInput a).length
  let V (a : AdviceInput) := (encAdviceContext a.1).length
  have hdraw := AmpSize.computesInTimeOn_of_tidy_sample hd
  have hsmall := hp.bind (u := T) hd (fun a _ _ _ z hz => by
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hz
    rw [congrArg Prod.fst hz])
  simp only [pure_bind] at hsmall
  obtain ⟨hop, _, _, _, N, hN⟩ := hsmall
  obtain ⟨_, _, _, _, F, hF⟩ := hf
  have hboth : ComputesTidilyInTimeOn (Operation := Empty)
      encAdvisedInput (encProd encAdviceContext em)
      (fun a => cf * (L a + 1) + (5 * (cp * (L a + 1)) + T a + 9))
      (fun a => ProbOracleComp.sample ((fun b => (a.1, b)) <$> draw (cycleRequestOf a))) := by
    refine ⟨hop, _, _, inferInstance, appendPTM F N, fun a => ?_⟩
    have h := (hF a).append (tm₂ := N) (prog₂ := fun _ => em <$> ProbOracleComp.sample (draw (cycleRequestOf a)))
      (t₂ := 5 * (cp * (L a + 1)) + T a + 9) (fun _ _ _ _ _ _ => hN a)
    simpa only [map_pure, bind_pure_comp, pure_bind, Functor.map_map, ProbOracleComp.sample_map,
      Function.comp_def, encProd_apply, encBits_apply, L] using h
  have hlast := hboth.bind (u := fun a => ce * (2 * V a + 1 + T a + 1)) he (fun a State oracle s z hz => by
    have hcontent := AmpSize.mem_eval_support_of_runWith_sample
      ((fun b => (a.1, b)) <$> draw (cycleRequestOf a)) oracle s z hz
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hcontent
    obtain ⟨b, hb, hpair⟩ := hcontent
    change ce * (((encProd encAdviceContext em) z.1).length + 1) ≤ _
    rw [← hpair, Cslib.Encoding.length_encProd]
    exact Nat.mul_le_mul_left _ (by
      have hlen := hdraw.length_le (cycleRequestOf a) hb
      dsimp only [V, T]
      omega))
  have hprog : ∀ a : AdviceInput, ProbOracleComp.sample
      (spec := fun _ : Empty × List Bool => List Bool) (prepareWithAdvice decorate draw a) =
    (ProbOracleComp.sample ((fun b => (a.1, b)) <$> draw (cycleRequestOf a))) >>= fun b =>
      pure (decorate b) := by
    intro a
    simp only [prepareWithAdvice, bind_pure_comp, ProbOracleComp.sample_map, Functor.map_map]
  simp_rw [← hprog] at hlast
  refine (AmpSize.computesInTimeOn_of_tidy_sample hlast).mono fun a => ?_
  change 5 * (cf * (L a + 1) + (5 * (cp * (L a + 1)) + T a + 9)) +
      ce * (2 * V a + 1 + T a + 1) + 9 ≤
    (25 * cp + 5 * cf + 2 * ce + 59) * (L a + V a + T a + 1)
  nlinarith [Nat.zero_le (L a), Nat.zero_le (V a), Nat.zero_le (T a)]

/-- Add the unchanged context to each of the two EXB test words. -/
def decorateQuadratic (a : AdviceContext × PackedCalls) : AdviceInput × AdviceInput × Bool :=
  ((a.1, a.2.1), (a.1, a.2.2.1), a.2.2.2)

theorem decorateQuadratic_linear :
    ComputableInDegree decorateQuadratic (encProd encAdviceContext encPackedCalls)
      (encProd encAdvisedInput (encProd encAdvisedInput encBool)) 1 1 := by
  let hc := ComputableInDegree.fst encAdviceContext encPackedCalls
  let hq := ComputableInDegree.snd encAdviceContext encPackedCalls
  exact (hc.prod hq.fst').prod ((hc.prod hq.snd'.fst').prod hq.snd'.snd')

end LevelledHE.Lib.MajorityAlt

end
