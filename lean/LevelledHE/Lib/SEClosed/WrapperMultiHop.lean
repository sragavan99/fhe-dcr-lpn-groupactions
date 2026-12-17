module

public import LevelledHE.Lib.SEClosed.Wrapper
import LevelledHE.Proofs.lem_se_multihop
import LevelledHE.Proofs.lem_se_uniform_sampler
import LevelledHE.Proofs.lem_se_tests
import LevelledHE.Lib.Reductions.Decay
import LevelledHE.Lib.Params.Growth
import LevelledHE.Lib.SELevelled.Distribution
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Crypto.Game.Linear

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Circuits Cslib.Probability Cslib.Crypto Filter
open Lib.SELevelled
open scoped NNReal

theorem closedError_nonneg (lam : ℕ) : 0 ≤ SE.closedError lam :=
  Real.rpow_nonneg (by norm_num) _

theorem dummyBound_nonneg {P : SE.PrimeSampler} {t : ℕ} (ht : t ∈ P.lengths) :
    0 ≤ P.dummyBound t := by
  have hδ := ENNReal.toReal_nonneg.trans (P.failure_le t ht)
  have hε := ENNReal.toReal_nonneg.trans (P.atom_le t ht 2 Nat.prime_two)
  unfold SE.PrimeSampler.dummyBound
  positivity

theorem uniform_length {P : SE.PrimeSampler} (hU : P.IsUniform) {lam : ℕ} (ht : SE.SetupTests lam) :
    (SE.params lam).t ∈ P.lengths := by
  obtain ⟨Q, hQ, _, _, _, _, htests⟩ := lem_se_uniform_sampler.2
  rw [hU.2.1, ← hQ.2.1]
  exact (htests lam ht).1

theorem uniform_negligible_of_uniform {P : SE.PrimeSampler} (hU : P.IsUniform) :
    P.NegligibleErrors := by
  obtain ⟨Q, hQ, _, hn, _⟩ := lem_se_uniform_sampler.2
  unfold SE.PrimeSampler.NegligibleErrors at hn ⊢
  simpa only [hU.2.2.1, hU.2.2.2, hQ.2.2.1, hQ.2.2.2] using hn

theorem closedError_le_logb (lam : ℕ) :
    SE.closedError lam ≤ (2 : ℝ) ^ (-((Real.logb 2 lam) ^ 2)) := by
  have hlog : Real.logb 2 (lam : ℝ) ≤ ((SE.params lam).v : ℝ) := by
    refine (Lib.Params.logb_le_clog lam).trans ?_
    exact_mod_cast Nat.clog_mono_right 2 (Nat.le_add_right lam 2)
  have hnonneg : 0 ≤ Real.logb 2 (lam : ℝ) := by
    cases lam with
    | zero => simp
    | succ n => exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_pos n)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (pow_le_pow_left₀ hnonneg hlog 2))

private theorem clear_encrypt (P : SE.PrimeSampler) {lam : ℕ} (hn : ¬ SE.SetupTests lam)
    (pk : List Bool) (b : Bool) : (SE.closedScheme P).encrypt lam pk b = pure [b] := by
  simp only [SE.closedScheme, SE.freshEnc, SE.paramsTestsPass, decide_eq_false hn, Bool.false_eq_true,
    ite_false, SE.DrawComp.run, cappedRun, OracleComp.interpret_pure]

private theorem clear_evaluate (P : SE.PrimeSampler) {lam : ℕ} (hn : ¬ SE.SetupTests lam)
    (pk : List Bool) (C : Σ m, Circuit Boolean.signature m 1) (cs : List (List Bool)) :
    (SE.closedScheme P).evaluate lam pk C cs =
      pure [C.2.eval Boolean.interpretation (fun i => (cs.getD i []).headD false) 0] := by
  simp only [SE.closedScheme, SE.closedEval, SE.paramsTestsPass, decide_eq_false hn, Bool.false_eq_true,
    ite_false, SE.DrawComp.run, cappedRun, OracleComp.interpret_pure, schemeOfBoolean_eval]

private theorem clear_decrypt (P : SE.PrimeSampler) {lam : ℕ} (hn : ¬ SE.SetupTests lam)
    (sk c : List Bool) : (SE.closedScheme P).decrypt lam sk c = c.headD false := by
  simp only [SE.closedScheme, SE.closedDec, SE.paramsTestsPass, decide_eq_false hn, Bool.false_eq_true,
    ite_false]

private theorem clear_go_mem (P : SE.PrimeSampler) {lam : ℕ} (hn : ¬ SE.SetupTests lam)
    (strategy : BooleanStrategy) (keys : List Bool × List Bool) (fuel : ℕ) (trace : MultiHopTrace)
    (htrace : ∀ c ∈ trace.outputs, c.1 = [c.2]) {out : MultiHopTrace}
    (hout : out ∈ (runMultiHop.go (fun C bits => C.eval Boolean.interpretation bits 0)
      (fun k => (SE.closedScheme P).encrypt lam k.1)
      (fun k => (SE.closedScheme P).evaluate lam k.1) lam strategy keys fuel trace).eval.support) :
    ∀ c ∈ out.outputs, c.1 = [c.2] := by
  induction fuel generalizing trace with
  | zero =>
    simp only [runMultiHop.go, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    rw [hout]
    exact htrace
  | succ fuel ih =>
    have happ (b : Bool) : ∀ c ∈ trace.outputs ++ [([b], b)], c.1 = [c.2] := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact htrace c hc
      · rw [List.mem_singleton.mp hc]
    rcases hs : strategy lam keys (trace.outputs.map Prod.fst) with _ | req
    · simp only [runMultiHop.go, hs, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      rw [hout]
      exact htrace
    · cases req with
      | encrypt b =>
        simp only [runMultiHop.go, hs, clear_encrypt P hn] at hout
        exact ih _ (happ b) hout
      | @evaluate m C operands =>
        let operand (i : Fin m) :=
          trace.outputs[(operands i).val]'(by simpa only [List.length_map] using (operands i).isLt)
        let cs := List.ofFn fun i => (operand i).1
        let b := C.eval Boolean.interpretation (fun i => (operand i).2) 0
        have hbits : (fun i : Fin m => (cs.getD i []).headD false) = fun i => (operand i).2 := by
          funext i
          rw [List.getD_eq_getElem _ _ (by simpa only [cs, List.length_ofFn] using i.isLt)]
          simp only [cs, List.getElem_ofFn]
          rw [htrace _ (List.getElem_mem _), List.headD_cons]
        simp only [runMultiHop.go, hs, clear_evaluate P hn] at hout
        change out ∈ (runMultiHop.go (fun C bits => C.eval Boolean.interpretation bits 0)
          (fun k => (SE.closedScheme P).encrypt lam k.1)
          (fun k => (SE.closedScheme P).evaluate lam k.1) lam strategy keys fuel
          ⟨trace.outputs ++ [([C.eval Boolean.interpretation _ 0], b)],
            trace.evaluations + 1, trace.stopped⟩).eval.support at hout
        rw [show (fun i : Fin m => (cs.getD i []).headD false) =
          (fun i => (operand i).2) from hbits] at hout
        exact ih _ (happ b) hout

/-- With failed setup tests, every finite prefix is a sequence of the correct clear singleton words. -/
theorem clear_multiHop_error (P : SE.PrimeSampler) {lam : ℕ} (hn : ¬ SE.SetupTests lam)
    (strategy : BooleanStrategy) :
    (MultiHopTrace.errorProbability (fheMultiHopRun (SE.closedScheme P) lam strategy)
      (fun keys => (SE.closedScheme P).decrypt lam keys.2) : ℝ) = 0 := by
  apply le_antisymm
  · rw [MultiHopTrace.errorProbability, NNReal.coe_iSup]
    apply ciSup_le
    intro fuel
    change ((ProbComp.eval (do
      let (keys, trace) ← fheMultiHopRun (SE.closedScheme P) lam strategy fuel
      pure (trace.outputs.any fun c => (SE.closedScheme P).decrypt lam keys.2 c.1 != c.2)))
        true).toReal ≤ 0
    suffices h : true ∉ (ProbComp.eval (do
      let (keys, trace) ← fheMultiHopRun (SE.closedScheme P) lam strategy fuel
      pure (trace.outputs.any fun c => (SE.closedScheme P).decrypt lam keys.2 c.1 != c.2))).support by
      rw [PMF.mem_support_iff, not_not] at h
      rw [h, ENNReal.toReal_zero]
    intro h
    simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at h
    obtain ⟨⟨keys, trace⟩, htrace, herr⟩ := h
    simp only [fheMultiHopRun, runMultiHop, ProbComp.eval_bind, PMF.mem_support_bind_iff,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at htrace
    obtain ⟨keys', _, trace', htrace', hpair⟩ := htrace
    cases hpair
    have h := clear_go_mem P hn strategy keys fuel ⟨[], 0, false⟩ (by simp) htrace'
    obtain ⟨c, hc, hm⟩ := List.any_eq_true.mp herr.symm
    simp only [clear_decrypt P hn, h c hc, List.headD_cons, bne_self_eq_false, Bool.false_eq_true] at hm
  · exact NNReal.coe_nonneg _

private theorem closed_multiHop_transfer (P : SE.PrimeSampler) (lam q : ℕ)
    (strategy : BooleanStrategy)
    (hstop : MultiHopTrace.Stops (fheMultiHopRun (SE.closedScheme P) lam strategy))
    (hbudget : MultiHopTrace.BoundedEvaluations (fheMultiHopRun (SE.closedScheme P) lam strategy) q) :
    let run := SE.closedMultiHopRun P lam (compileStrategy strategy)
    MultiHopTrace.Stops run ∧ MultiHopTrace.BoundedEvaluations run q ∧
      MultiHopTrace.errorProbability (fheMultiHopRun (SE.closedScheme P) lam strategy)
        (fun keys => (SE.closedScheme P).decrypt lam keys.2) =
      MultiHopTrace.errorProbability run (fun keys => SE.closedDec lam keys.sk) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold MultiHopTrace.Stops at hstop ⊢
    rw [← hstop]
    apply congrArg iSup
    funext fuel
    change Game.succProbability (ProbComp.eval (do
      let r ← SE.closedMultiHopRun P lam (compileStrategy strategy) fuel; pure r.2.stopped)) =
      Game.succProbability (ProbComp.eval (do
        let r ← fheMultiHopRun (SE.closedScheme P) lam strategy fuel; pure r.2.stopped))
    rw [eval_fheMultiHop_score_eq P lam strategy fuel (fun _ trace => trace.stopped)]
  · intro fuel result hresult
    apply hbudget fuel (encodeResult result)
    rw [eval_fheMultiHopRun_eq P lam strategy fuel, PMF.mem_support_map_iff]
    exact ⟨result, hresult, rfl⟩
  · unfold MultiHopTrace.errorProbability
    apply congrArg iSup
    funext fuel
    change Game.succProbability (ProbComp.eval (do
      let r ← fheMultiHopRun (SE.closedScheme P) lam strategy fuel
      pure (r.2.outputs.any fun c => SE.closedDec lam r.1.2 c.1 != c.2))) =
      Game.succProbability (ProbComp.eval (do
        let r ← SE.closedMultiHopRun P lam (compileStrategy strategy) fuel
        pure (r.2.outputs.any fun c => SE.closedDec lam r.1.sk c.1 != c.2)))
    rw [eval_fheMultiHop_score_eq P lam strategy fuel
      (fun sk trace => trace.outputs.any fun c => SE.closedDec lam sk c.1 != c.2)]

/-- The closed wrapper's quantitative adaptive correctness, including off-domain clear exactness. -/
theorem closedScheme_multiHop_bounds (P : SE.PrimeSampler) (lam q : ℕ)
    (strategy : BooleanStrategy)
    (hstop : MultiHopTrace.Stops (fheMultiHopRun (SE.closedScheme P) lam strategy))
    (hbudget : MultiHopTrace.BoundedEvaluations (fheMultiHopRun (SE.closedScheme P) lam strategy) q) :
    let err := (MultiHopTrace.errorProbability (fheMultiHopRun (SE.closedScheme P) lam strategy)
      (fun keys => (SE.closedScheme P).decrypt lam keys.2) : ℝ)
    let clean := ((q + 1 : ℕ) : ℝ) * SE.closedError lam
    (¬ SE.SetupTests lam → err = 0) ∧
    ((SE.params lam).t ∈ P.lengths →
      err ≤ P.dummyBound (SE.params lam).t + (q : ℝ) * SE.closedError lam) ∧
    (P.IsUniform → err ≤ clean ∧ clean ≤ ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((Real.logb 2 lam) ^ 2))) := by
  have ⟨hs, hb, heq⟩ := closed_multiHop_transfer P lam q strategy hstop hbudget
  let err := (MultiHopTrace.errorProbability (fheMultiHopRun (SE.closedScheme P) lam strategy)
    (fun keys => (SE.closedScheme P).decrypt lam keys.2) : ℝ)
  let clean := ((q + 1 : ℕ) : ℝ) * SE.closedError lam
  have hclear : ¬ SE.SetupTests lam → err = 0 := fun hn => clear_multiHop_error P hn strategy
  refine ⟨hclear, ?_, ?_⟩
  · intro ht
    by_cases hp : SE.SetupTests lam
    · change err ≤ _
      dsimp only [err]
      rw [heq]
      exact (lem_se_multihop P lam q hp ht (compileStrategy strategy) hs hb).2.1
    · change err ≤ _
      rw [hclear hp]
      exact add_nonneg (dummyBound_nonneg ht) (mul_nonneg (Nat.cast_nonneg _) (closedError_nonneg lam))
  · intro hU
    refine ⟨?_, mul_le_mul_of_nonneg_left (closedError_le_logb lam) (Nat.cast_nonneg _)⟩
    by_cases hp : SE.SetupTests lam
    · change err ≤ clean
      dsimp only [err]
      rw [heq]
      have ht := uniform_length hU hp
      have h := (lem_se_multihop P lam q hp ht (compileStrategy strategy) hs hb).2
      exact h.1.trans (h.2 hU)
    · change err ≤ clean
      rw [hclear hp]
      exact mul_nonneg (Nat.cast_nonneg _) (closedError_nonneg lam)

end LevelledHE.Lib.SEClosed

end
