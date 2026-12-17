module

public import LevelledHE.Lib.SEClosed.WrapperMultiHop
public import LevelledHE.Lib.SEClosed.Score
import LevelledHE.Lib.SEClosed.Basics
import LevelledHE.Lib.SELevelled.RawCorrect
import LevelledHE.Lib.SELevelled.Bounds
import LevelledHE.Lib.SECycle.ExactView
import LevelledHE.Lib.Efficiency.SizeBounds
import LevelledHE.Lib.FHE.CycleDecay
import LevelledHE.Proofs.lem_se_samplers
import CslibFrontier.Foundations.Control.Monad.MapM
import Cslib.Foundations.Control.Monad.IsMonadHom.List
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Filter Turing.MultiTapeTM
open Lib.SELevelled
open scoped NNReal

/-- The length functions on both wrappers use the same canonical bundle width. -/
theorem closedWidth_le (lam : ℕ) (hl : 2 ≤ lam) :
    (SE.closedCiphertextWidth lam : ℝ) ≤ 2 ^ 23 * Real.logb 2 lam ^ 6 :=
  width_le lam hl

theorem closedWidth_poly : PolynomiallyBounded SE.closedCiphertextWidth := by
  apply ((PolynomiallyBounded.const (2 ^ 17)).mul (Efficiency.polynomiallyBounded_logLam.pow 6)).mono
  apply Eventually.of_forall
  intro lam
  change SE.closedCiphertextWidth lam ≤ 2 ^ 17 * logLam lam ^ 6
  unfold SE.closedCiphertextWidth
  split
  · exact (raw_width_lt lam).le
  · have h := Lib.Params.one_le_logLam lam
    exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))

private theorem closedError_negligible :
    Negligible (fun lam => Real.toNNReal (SE.closedError lam)) :=
  negligible_of_eventually_le FHE.negligible_two_rpow_cycle_logSquare
    (Eventually.of_forall fun lam => Real.toNNReal_le_toNNReal ((closedError_le_logb lam).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [sq_nonneg (Real.logb 2 (lam : ℝ))]))))

/-- Fourth-power coverage lets the adaptive error bound be used eventually. -/
theorem closedScheme_multiHopCorrect (P : SE.PrimeSampler)
    (coverage : ∃ t₁, P.CoversFourthPowersFrom t₁) (hnegl : P.NegligibleErrors) :
    MultiHopCorrect (SE.closedScheme P) := by
  intro strategy q hq hstop hbudget
  have hsum := ((hnegl.1.const_mul 2).add hnegl.2).add (closedError_negligible.polynomiallyBounded_mul hq)
  apply negligible_of_eventually_le hsum
  filter_upwards [SECycle.keyCycleDefined_eventually P coverage] with lam ht
  have hb := (closedScheme_multiHop_bounds P lam (q lam) strategy (hstop lam) (hbudget lam)).2.1 ht.2
  apply NNReal.coe_le_coe.mp
  refine hb.trans ?_
  simp only [SE.PrimeSampler.dummyBound, Pi.add_apply, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_toNNReal _ (closedError_nonneg lam)]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal (P.delta (SE.params lam).t)) (by norm_num))
      (Real.le_coe_toNNReal (P.epsilon (SE.params lam).t))) le_rfl

private noncomputable def closedErrorTail (lam : ℕ) (keys : SE.ClosedKeys)
    (D : Σ m, SE.SchemeCircuit m) (μ : Fin D.1 → Bool) : SE.DrawComp Bool := do
  let cs ← (List.finRange D.1).mapM fun i => SE.freshEnc lam keys.pk (μ i)
  let c ← SE.closedEval lam keys.evk D cs
  pure (SE.closedDec lam keys.sk c != D.2.eval SE.schemeInterpretation μ 0)

private theorem eval_draw_mapM {α β : Type} (xs : List α) (f : α → SE.DrawComp β) :
    (SE.DrawComp.run (xs.mapM f)).eval = xs.mapM (fun a => (f a).run.eval) := by
  simp only [eval_draw]
  exact (OracleComp.isMonadHom_evalWith _).map_listMapM f xs

private theorem wrapper_law (P : SE.PrimeSampler) (lam : ℕ)
    (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) (hbits : bits.length = C.1) :
    (correctnessError (SE.closedScheme P) lam C bits).eval =
      (SE.closedKeyGen P lam).eval.bind (fun keys =>
        (closedErrorTail lam keys ⟨C.1, SE.schemeOfBoolean C.2⟩ (BitString.ofList C.1 bits)).run.eval) := by
  let E := SE.closedScheme P
  let μ := BitString.ofList C.1 bits
  have hb : (List.finRange C.1).map μ = bits := by
    rw [← List.ofFn_eq_map, BitString.ofFn_ofList_eq_take, ← hbits, List.take_left]
  have hkeys : ((SE.closedScheme P).keyGen lam).eval = (SE.closedKeyGen P lam).eval.map encodeKeys :=
    ProbComp.eval_map _ _
  simp only [correctnessError, hkeys, ProbComp.eval_bind, PMF.bind_map]
  apply PMF.bind_congr_on_support
  intro keys hk
  have henc : (fun b => E.encrypt lam (encodeKeys keys).1 b) = fun b => (SE.freshEnc lam keys.pk b).run :=
    funext (closedScheme_encrypt_on_key P hk)
  change (E.encryptBits lam (encodeKeys keys).1 bits).eval.bind _ =
    (closedErrorTail lam keys ⟨C.1, SE.schemeOfBoolean C.2⟩ μ).run.eval
  simp only [Homomorphic.Scheme.encryptBits, henc, ProbComp.eval_mapM, closedErrorTail,
    eval_draw_bind, eval_draw_mapM]
  conv_lhs => rw [← hb, List.mapM_map]
  apply congrArg (PMF.bind _)
  funext cs
  simp only [closedScheme_evaluate_on_key P hk, schemeOfBoolean_eval, eval_draw_pure, ProbComp.eval_pure]
  rw [hb]
  rfl

private theorem closedErrorTail_clear {lam : ℕ} (hn : ¬ SE.SetupTests lam) (keys : SE.ClosedKeys)
    (D : Σ m, SE.SchemeCircuit m) (μ : Fin D.1 → Bool) :
    (closedErrorTail lam keys D μ).run.eval = PMF.pure false := by
  have hp : SE.paramsTestsPass lam = false := decide_eq_false hn
  have hread (i : Fin D.1) : (((List.finRange D.1).map (fun j => [μ j])).getD i []).headD false = μ i := by
    have hi : i.val < ((List.finRange D.1).map (fun j => [μ j])).length := by simp
    rw [List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_finRange]
    rfl
  simp only [closedErrorTail, SE.freshEnc, SE.closedEval, SE.closedDec, hp, Bool.false_eq_true, ite_false,
    List.mapM_pure, eval_draw_bind, eval_draw_pure, PMF.pure_bind, hread, List.headD_cons, bne_self_eq_false]

private theorem closedErrorTail_le {lam : ℕ} (ht : SE.SetupTests lam)
    {key : SE.ClosedKey (SE.params lam).toTransitionParams} (hk : key.Valid)
    (D : Σ m, SE.SchemeCircuit m) (μ : Fin D.1 → Bool) :
    Pr[(closedErrorTail lam key.words D μ).run.eval, {true}] ≤ SE.closedError lam := by
  unfold closedErrorTail
  rw [eval_draw_bind]
  apply Lanes.prob_bind_le _ _ _ (closedError_nonneg lam)
  intro cs hcs
  obtain ⟨hlen, hfresh⟩ := fresh_batch_support lam key.words.pk μ hcs
  have hw : List.ofFn (fun i : Fin D.1 => cs.getD i []) = cs := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, hlen]
    · intro i hi hvalid
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hvalid]
  rw [eval_draw_bind]
  change Pr[((SE.closedEval lam key.words.evk D cs).run.eval.bind
      (PMF.pure ∘ fun c => SE.closedDec lam key.words.sk c != D.2.eval SE.schemeInterpretation μ 0)), {true}]
    ≤ SE.closedError lam
  rw [PMF.bind_pure_comp, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_toReal_mono_on_support _ (t :=
    {c | ¬ SE.closedGood lam key.words.sk c (D.2.eval SE.schemeInterpretation μ 0)}) ?_).trans ?_
  · intro c _ hc hg
    simp only [Set.mem_preimage, Set.mem_singleton_iff, closedDec_eq_of_good hg, bne_self_eq_false,
      Bool.false_eq_true] at hc
  · rw [← hw]
    exact closedEval_bad_of_good_words ht hk _ _ μ (fun i => closedEnc_good ht hk (μ i) (hfresh i))

/-- Transport the one-shot Boolean experiment to the raw key, encryption and evaluator laws,
following the fixed-key averaging argument of Part I's `passing_correctness_le`. -/
theorem closedScheme_oneHop_bounds (P : SE.PrimeSampler) (lam : ℕ)
    (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) (hbits : bits.length = C.1) :
    let err := ((correctnessError (SE.closedScheme P) lam C bits).succProbability : ℝ)
    (¬ SE.SetupTests lam → err = 0) ∧
      ((SE.params lam).t ∈ P.lengths → err ≤ P.dummyBound (SE.params lam).t + SE.closedError lam) := by
  let D : Σ m, SE.SchemeCircuit m := ⟨C.1, SE.schemeOfBoolean C.2⟩
  let μ := BitString.ofList C.1 bits
  let law := (SE.closedKeyGen P lam).eval
  let post := fun keys => (closedErrorTail lam keys D μ).run.eval
  have he : ((correctnessError (SE.closedScheme P) lam C bits).succProbability : ℝ) =
      Pr[law.bind post, {true}] := by
    change ((correctnessError (SE.closedScheme P) lam C bits).eval true).toReal = _
    rw [wrapper_law P lam C bits hbits, PMF.toOuterMeasure_apply_singleton]
  dsimp only
  rw [he]
  have hclear (hn : ¬ SE.SetupTests lam) : Pr[law.bind post, {true}] = 0 := by
    have hpost : post = fun _ => PMF.pure false := funext fun keys => closedErrorTail_clear hn keys D μ
    rw [hpost, PMF.bind_const, PMF.toOuterMeasure_apply_singleton, PMF.pure_apply_of_ne _ _ (by decide),
      ENNReal.toReal_zero]
  refine ⟨hclear, ?_⟩
  intro ht
  by_cases hp : SE.SetupTests lam
  · let pre : Set SE.ClosedKeys := {keys | ∃ key : SE.ClosedKey (SE.params lam).toTransitionParams,
      key.Valid ∧ keys = key.words}
    have hreject : Pr[law, preᶜ] ≤ P.dummyBound (SE.params lam).t := by
      calc
        _ ≤ Pr[law, {keys | keys.sk = [false]}] := by
          apply PMF.toOuterMeasure_toReal_mono_on_support
          intro keys hkeys hb
          rcases closedKeyGen_supported P hp hkeys with h | h
          · exact congrArg SE.ClosedKeys.sk h
          · exact False.elim (hb h)
        _ = ((SE.drawModulus P (SE.params lam).t).eval none).toReal :=
          closedKeyGen_dummy_probability P hp
        _ ≤ P.dummyBound (SE.params lam).t := (lem_se_samplers.1 _ _ hp.t_ge ht).2.1
    refine (PMF.toOuterMeasure_bind_failure_toReal_le law post pre _ (closedError_nonneg lam) ?_).trans
      (add_le_add hreject le_rfl)
    rintro keys _ ⟨key, hk, rfl⟩
    exact closedErrorTail_le hp hk D μ
  · rw [hclear hp]
    exact add_nonneg (dummyBound_nonneg ht) (closedError_nonneg lam)

/-- The one-shot bound applies to arbitrary arity and arbitrary circuit families. -/
theorem closedScheme_negligiblyCorrect (P : SE.PrimeSampler)
    (coverage : ∃ t₁, P.CoversFourthPowersFrom t₁) (hnegl : P.NegligibleErrors) :
    ∀ (C : ℕ → Σ m, Circuit Boolean.signature m 1) (bits : ℕ → List Bool),
      (∀ lam, (bits lam).length = (C lam).1) →
      Negligible fun lam => (correctnessError (SE.closedScheme P) lam (C lam) (bits lam)).succProbability := by
  intro C bits hbits
  have hsum := ((hnegl.1.const_mul 2).add hnegl.2).add closedError_negligible
  apply negligible_of_eventually_le hsum
  filter_upwards [SECycle.keyCycleDefined_eventually P coverage] with lam ht
  have hb := (closedScheme_oneHop_bounds P lam (C lam) (bits lam) (hbits lam)).2 ht.2
  apply NNReal.coe_le_coe.mp
  refine hb.trans ?_
  simp only [SE.PrimeSampler.dummyBound, Pi.add_apply, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_ofNat, Real.coe_toNNReal _ (closedError_nonneg lam)]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal (P.delta (SE.params lam).t)) (by norm_num))
      (Real.le_coe_toNNReal (P.epsilon (SE.params lam).t))) le_rfl

end LevelledHE.Lib.SEClosed

end
