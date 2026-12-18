module

public import LevelledHE.Statements.lem_se_multihop
import LevelledHE.Proofs.lem_se_samplers
import LevelledHE.Proofs.lem_se_uniform_sampler
import LevelledHE.Lib.SEClosed.Score
import LevelledHE.Lib.ClosedAlt.Adaptive
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Lib.SEClosed Lib.ClosedAlt

/-- The prefix argument uses Part I's `probability_bad_go` for each supported ordinary key.
Prime failure or collision is charged separately, also when the budget is zero. -/
private theorem closed_prefix_bound (P : SE.PrimeSampler) {lam : ℕ} (ht : SE.SetupTests lam)
    (hP : (SE.params lam).t ∈ P.lengths)
    (strategy : MultiHopStrategy SE.SchemeCircuit SE.ClosedKeys)
    (q : ℕ) (hbudget : MultiHopTrace.BoundedEvaluations (SE.closedMultiHopRun P lam strategy) q)
    (event : Set (SE.ClosedKeys × MultiHopTrace))
    (hevent : ∀ (key : SE.ClosedKey (SE.params lam).toTransitionParams), key.Valid → ∀ trace,
      (key.words, trace) ∈ event → trace ∈ BadTrace (SE.closedGood lam key.words.sk)) (fuel : ℕ) :
    Pr[(SE.closedMultiHopRun P lam strategy fuel).eval, event] ≤
      P.dummyBound (SE.params lam).t + (q : ℝ) * SE.closedError lam := by
  classical
  let value := fun {m : ℕ} (C : SE.SchemeCircuit m) bits => C.eval SE.schemeInterpretation bits 0
  let encrypt := fun (keys : SE.ClosedKeys) b => (SE.freshEnc lam keys.pk b).run
  let evaluate := fun (keys : SE.ClosedKeys) C cs => (SE.closedEval lam keys.evk C cs).run
  let keyLaw := (SE.closedKeyGen P lam).eval
  let init : MultiHopTrace := ⟨[], 0, false⟩
  let go := fun keys => runMultiHop.go value encrypt evaluate lam strategy keys fuel init
  let post := fun keys => (go keys).eval.map (fun trace => (keys, trace))
  let ε := SE.closedError lam
  have hε : 0 ≤ ε := Real.rpow_nonneg (by norm_num) _
  have hbudget' (keys : SE.ClosedKeys) (hkey : keys ∈ keyLaw.support)
      (trace : MultiHopTrace) (htrace : trace ∈ (go keys).eval.support) :
      trace.evaluations ≤ init.evaluations + q := by
    have hr : (keys, trace) ∈ (SE.closedMultiHopRun P lam strategy fuel).eval.support := by
      simp only [SE.closedMultiHopRun, runMultiHop, ProbComp.eval_bind,
        PMF.mem_support_bind_iff, ProbComp.eval_pure, PMF.mem_support_pure_iff]
      exact ⟨keys, hkey, trace, htrace, rfl⟩
    simpa only [init, Nat.zero_add] using hbudget fuel (keys, trace) hr
  have hrun : (SE.closedMultiHopRun P lam strategy fuel).eval = keyLaw.bind post := by
    simp only [SE.closedMultiHopRun, runMultiHop, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  let pre : Set SE.ClosedKeys := {keys | ∃ key : SE.ClosedKey (SE.params lam).toTransitionParams,
    key.Valid ∧ keys = key.words}
  have hreject : Pr[keyLaw, preᶜ] ≤ P.dummyBound (SE.params lam).t := by
    calc
      _ ≤ Pr[keyLaw, {keys | keys.sk = [false]}] := by
        apply PMF.toOuterMeasure_toReal_mono_on_support
        intro keys hkeys hb
        rcases closedKeyGen_supported P ht hkeys with h | h
        · exact congrArg SE.ClosedKeys.sk h
        · exact False.elim (hb h)
      _ = ((SE.drawModulus P (SE.params lam).t).eval none).toReal :=
        closedKeyGen_dummy_probability P ht
      _ ≤ P.dummyBound (SE.params lam).t := (lem_se_samplers.1 _ _ ht.t_ge hP).2.1
  rw [hrun]
  refine (PMF.toOuterMeasure_bind_failure_toReal_le keyLaw post pre event
    (mul_nonneg (Nat.cast_nonneg q) hε) ?_).trans (add_le_add hreject le_rfl)
  rintro keys hkey ⟨key, hk, rfl⟩
  have hbranch : Pr[(go key.words).eval, BadTrace (SE.closedGood lam key.words.sk)] ≤
      (q : ℝ) * ε := by
    apply probability_bad_go value encrypt evaluate lam strategy _ _ hε
    · exact fun b c hc => closedEnc_good ht hk b hc
    · exact fun _ C inputs bits hi => closedEval_bad_of_good_words ht hk C inputs bits hi
    · simp [init, BadTrace]
    · exact hbudget' _ hkey
  simp only [post, PMF.toOuterMeasure_map_apply]
  exact (PMF.toOuterMeasure_toReal_mono_on_support _ (fun trace _ he =>
    hevent key hk trace he)).trans hbranch

set_option maxHeartbeats 500000 in
theorem lem_se_multihop : Statements.lem_se_multihop := by
  intro P lam q ht hP strategy
  dsimp only
  intro _ hbudget
  refine ⟨?_, ?_, ?_⟩
  · apply ciSup_le
    intro fuel
    apply closed_prefix_bound P ht hP strategy q hbudget _ ?_ fuel
    intro key _ trace htrace
    change key.words.sk = [false] ∨ ∃ c ∈ trace.outputs, ¬ SE.closedGood lam key.words.sk c.1 c.2
      at htrace
    rcases htrace with h | h
    · simp [SE.ClosedKey.words, SE.secretKeyWord] at h
    · exact h
  · rw [MultiHopTrace.errorProbability, NNReal.coe_iSup]
    apply ciSup_le
    intro fuel
    let event : Set (SE.ClosedKeys × MultiHopTrace) :=
      {r | (r.2.outputs.any fun c => SE.closedDec lam r.1.sk c.1 != c.2) = true}
    have hprob : ((show Cslib.Crypto.Experiment from do
        let (keys, trace) ← SE.closedMultiHopRun P lam strategy fuel
        pure (trace.outputs.any fun (c, bit) => SE.closedDec lam keys.sk c != bit)).succProbability : ℝ) =
        Pr[(SE.closedMultiHopRun P lam strategy fuel).eval, event] := by
      change (ProbComp.eval (do
        let (keys, trace) ← SE.closedMultiHopRun P lam strategy fuel
        pure (trace.outputs.any fun (c, bit) => SE.closedDec lam keys.sk c != bit)) true).toReal = _
      simp only [ProbComp.eval_bind, ProbComp.eval_pure]
      let test := fun r : SE.ClosedKeys × MultiHopTrace =>
        r.2.outputs.any (fun c => SE.closedDec lam r.1.sk c.1 != c.2)
      let law := (SE.closedMultiHopRun P lam strategy fuel).eval
      change (law.bind (PMF.pure ∘ test) true).toReal = _
      rw [PMF.bind_pure_comp, PMF.map_apply_eq_toOuterMeasure]
    rw [hprob]
    apply closed_prefix_bound P ht hP strategy q hbudget event ?_ fuel
    intro key _ trace htrace
    rcases List.any_eq_true.mp htrace with ⟨c, hc, hdec⟩
    refine ⟨c, hc, fun hg => ?_⟩
    simp [closedDec_eq_of_good hg] at hdec
  · intro hU
    obtain ⟨P₀, hU₀, _, _, _, hbounds, htests⟩ := lem_se_uniform_sampler.2
    have hd : P.delta = P₀.delta := hU.2.2.1.trans hU₀.2.2.1.symm
    have he : P.epsilon = P₀.epsilon := hU.2.2.2.trans hU₀.2.2.2.symm
    have hδ : P.dummyBound (SE.params lam).t ≤ SE.closedError lam := by
      simp only [SE.PrimeSampler.dummyBound, hd, he]
      exact (hbounds (SE.params lam).v (htests lam ht).2.1).2.2.2.2.1
    push_cast
    rw [add_mul, one_mul]
    linarith only [hδ]

end LevelledHE

end
