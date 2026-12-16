module

public import LevelledHE.Lib.EfficiencyAlt.P1KeyGenMachineAgreement
public import LevelledHE.Lib.FHE.ClosedWrapper
import LevelledHE.Lib.FHEKeyGenAlt.ClosedKeyGenFormat
import LevelledHE.Lib.Efficiency.SamplerComposite
import LevelledHE.Sanity.Samplers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Probability.PMF.Bind

/-! A strict machine for the closed KeyGen law in the bit-word wrapper. -/

@[expose] public section

namespace LevelledHE.Lib.FHEKeyGenAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open EfficiencyAlt (KeyGenTransitionInput encKeyGenTransitionInput KeyGenTransition
  encKeyGenTransition KeyGenTransitionLaw)

private abbrev FactorPair := ℕ × ℕ
private abbrev encFactorPair : FactorPair ↪ List Bool := encProd encNat encNat
private abbrev encOptionalFactors : Option FactorPair ↪ List Bool := encSilentOption encFactorPair
private abbrev encAfterDraw : ℕ × Option FactorPair ↪ List Bool :=
  encProd encUnary encOptionalFactors
private abbrev encWords : List Bool × List Bool ↪ List Bool := encProd encBits encBits

private def transitionInput (a : FactorInput) : KeyGenTransitionInput :=
  let p := a.2.1
  let q := a.2.2
  let N := p * q
  (a.1, N, N, (p - 1) * (q - 1))

private theorem transitionInput_polyTime :
    ComputableInPolyTime transitionInput encFactorInput encKeyGenTransitionInput := by
  have hn := fst encUnary encFactorPair
  have hf := snd encUnary encFactorPair
  have hp := hf.fst'
  have hq := hf.snd'
  have hN := binary_mul' hp hq
  have hphi := binary_mul' (binary_sub' hp (const 1)) (binary_sub' hq (const 1))
  exact hn.prod (hN.prod (hN.prod hphi))

private noncomputable def ordinaryKeyGen (S : LevelledSetup)
    (transition : KeyGenTransitionInput → ProbComp KeyGenTransition) (a : FactorInput) :
    ProbComp (List Bool × List Bool) :=
  (fun d => ordinaryKeyWords S (a, d.1)) <$> transition (transitionInput a)

set_option maxHeartbeats 800000 in
private theorem ordinaryKeyGen_isPPTOn (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    {transition : KeyGenTransitionInput → ProbComp KeyGenTransition}
    (htransition : IsPPTOn encKeyGenTransitionInput encKeyGenTransition transition) :
    IsPPTOn encFactorInput encWords (ordinaryKeyGen S transition) := by
  have hformat : ComputableInPolyTime
      (fun p : FactorInput × KeyGenTransition => ordinaryKeyWords S (p.1, p.2.1))
      (encProd encFactorInput encKeyGenTransition) encWords :=
    (ordinaryKeyWords_polyTime S htable).comp
      ((fst encFactorInput encKeyGenTransition).prod (snd encFactorInput encKeyGenTransition).fst')
  have hraw : IsPPTOn encFactorInput encKeyGenTransition (transition ∘ transitionInput) :=
    htransition.preprocess (prepare := transitionInput) transitionInput_polyTime
  have hmapped := hraw.map_with (f := fun a d => ordinaryKeyWords S (a, d.1)) hformat
  exact hmapped.congr fun a => by simp only [Function.comp_apply, ordinaryKeyGen]

private noncomputable def keyGenOnPassingTests (S : LevelledSetup)
    (transition : KeyGenTransitionInput → ProbComp KeyGenTransition) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let factors ← (drawModulus (S.prm n).t (logLam n)).run
  factors.elim (pure (dummyKeyWords S n)) fun pq => ordinaryKeyGen S transition (n, pq)

private theorem keyGenOnPassingTests_isPPTOn (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    {transition : KeyGenTransitionInput → ProbComp KeyGenTransition}
    (htransition : IsPPTOn encKeyGenTransitionInput encKeyGenTransition transition) :
    IsPPTOn encUnary encWords (keyGenOnPassingTests S transition) := by
  have ht := Efficiency.unary_t_at_lambda S htable
  have hdraw := Efficiency.isPPTOn_drawModulus.preprocess (ht.prod Efficiency.unary_logLam)
  have hopt := snd encUnary encOptionalFactors
  have hno := ((dummyKeyWords_polyTime S htable).comp (fst encUnary encOptionalFactors)).isPPTOn
  have hprep := (fst encUnary encOptionalFactors).comp (fst encAfterDraw encFactorPair)
  have hyes := (ordinaryKeyGen_isPPTOn S htable htransition).preprocess
    (hprep.prod (snd encAfterDraw encFactorPair))
  have hafter := IsPPTOn.optionElim
    (onSome := fun (a : ℕ × Option FactorPair) pq => ordinaryKeyGen S transition (a.1, pq))
    hopt hno hyes
  exact hdraw.bind_with
    (second := fun n o => o.elim (pure (dummyKeyWords S n)) fun pq =>
      ordinaryKeyGen S transition (n, pq)) hafter

private theorem totient_of_mem_drawModulus {t v p q : ℕ}
    (h : some (p, q) ∈ (ProbComp.eval (drawModulus t v).run).support) :
    (p * q).totient = (p - 1) * (q - 1) := by
  have hne := Sanity.Samplers.drawModulus_ne t v p q h
  rw [Sanity.Samplers.support_run] at h
  simp only [drawModulus, drawPrime, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_query] at h
  obtain ⟨a, ha, h⟩ := h
  cases a with
  | none => simp at h
  | some p' =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query] at h
    obtain ⟨b, hb, h⟩ := h
    cases b with
    | none => simp at h
    | some q' =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      have hp := (Sanity.Samplers.good_of_mem_support_prime ha).1
      have hq := (Sanity.Samplers.good_of_mem_support_prime hb).1
      rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne),
        Nat.totient_prime hp, Nat.totient_prime hq]

private theorem closedKeyWords_clear (S : LevelledSetup) (n : ℕ) (h : ¬ S.Tests n) :
    FHE.closedKeyWords S n ⟨.empty, .empty, .empty⟩ = ([], [false]) := by
  simp only [FHE.closedKeyWords, Main.secretWord, ite_eq_right h]
  rfl

private theorem closedKeyWords_dummy (S : LevelledSetup) (n : ℕ) (h : S.Tests n) :
    FHE.closedKeyWords S n ⟨.modulus 0, .zero, .factors 0 0⟩ = dummyKeyWords S n := by
  simp only [FHE.closedKeyWords, Main.secretWord, ite_eq_left h]
  rfl

private theorem closedKeyWords_ordinary (S : LevelledSetup) (n p q : ℕ) (d : TransitionData)
    (h : S.Tests n) :
    FHE.closedKeyWords S n ⟨.modulus (p * q), .key d, .factors p q⟩ =
      ordinaryKeyWords S ((n, (p, q)), d) := by
  simp only [FHE.closedKeyWords, Main.secretWord, ite_eq_left h]
  rfl

open Classical in
set_option maxHeartbeats 650000 in
private theorem eval_keyGenOnPassingTests (S : LevelledSetup)
    {transition : KeyGenTransitionInput → ProbComp KeyGenTransition}
    (hlaw : KeyGenTransitionLaw S transition) (n : ℕ) (h : S.Tests n) :
    ProbComp.eval (keyGenOnPassingTests S transition n) =
      ProbComp.eval ((FHE.closedScheme S).keyGen n) := by
  simp only [keyGenOnPassingTests, FHE.closedScheme, LevelledSetup.closedKeyGen, ite_eq_left h,
    Efficiency.drawRun_bind, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind]
  apply PMF.bind_congr_on_support
  intro o ho
  cases o with
  | none =>
    simp only [Option.elim_none, Efficiency.drawRun_pure, ProbComp.eval_pure, PMF.pure_map,
      closedKeyWords_dummy S n h]
  | some pq =>
    obtain ⟨p, q⟩ := pq
    have hphi := totient_of_mem_drawModulus ho
    simp only [Option.elim_some, ordinaryKeyGen, transitionInput, ← hphi,
      Efficiency.drawRun_bind, Efficiency.drawRun_pure, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rw [hlaw n (p * q) (p * q) h, PMF.map]
    apply PMF.bind_congr_on_support
    rintro ⟨d, xs⟩ _
    simp only [Function.comp_apply, closedKeyWords_ordinary S n p q d h]

open Classical in
/-- With a parameter table and a certified transition sampler, the closed wrapper's KeyGen
executes the frozen capped distribution and emits both fixed-format key words. -/
theorem isPPTOn_closedKeyGen (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    {transition : KeyGenTransitionInput → ProbComp KeyGenTransition}
    (htransition : IsPPTOn encKeyGenTransitionInput encKeyGenTransition transition)
    (hlaw : KeyGenTransitionLaw S transition) :
    IsPPTOn encUnary (encProd encBits encBits) (FHE.closedScheme S).keyGen := by
  have htest : ComputableInPolyTime (fun n => decide (S.Tests n)) encUnary encBool :=
    encParamTable_testsPass_polyTime htable
  have hpass := keyGenOnPassingTests_isPPTOn S htable htransition
  have hclear : ComputableInPolyTime (fun _ : ℕ => ([], [false])) encUnary encWords :=
    const ([], [false])
  refine (IsPPTOn.ite (condition := S.Tests) htest hpass hclear.isPPTOn).congr fun n => ?_
  by_cases h : S.Tests n
  · rw [ite_eq_left h]
    exact eval_keyGenOnPassingTests S hlaw n h
  · simp only [FHE.closedScheme, LevelledSetup.closedKeyGen, ite_eq_right h,
      Efficiency.drawRun_pure, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_map,
      closedKeyWords_clear S n h]

end LevelledHE.Lib.FHEKeyGenAlt

end
