module

public import LevelledHE.Lib.FHE.ClosedWrapper
public import LevelledHE.Statements.lem_multihop
import LevelledHE.Lib.Reductions.Decay
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The compiled strategy sees the same ciphertext occurrences. Scoring the transcript
commutes with encoding the generated keys. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits Filter
open scoped NNReal

private abbrev BooleanStrategy :=
  MultiHopStrategy (fun m => Circuit Boolean.signature m 1) (List Bool × List Bool)

private def compileRequest {k : ℕ} :
    MultiHopRequest (fun m => Circuit Boolean.signature m 1) k →
      MultiHopRequest (fun m => NandCircuit m 1) k
  | .encrypt b => .encrypt b
  | .evaluate C operands => .evaluate (closedCircuit C) operands

/-- Give the strategy the encoded key pair and translate only its circuit, preserving the
indices of the operand occurrences. -/
private noncomputable def compileStrategy (S : LevelledSetup) (strategy : BooleanStrategy) :
    MultiHopStrategy (fun m => NandCircuit m 1) ClosedKeys :=
  fun n keys transcript => (strategy n (closedKeyWords S n keys) transcript).map compileRequest

private theorem multiHop_go_eq (S : LevelledSetup) (n : ℕ) {keys : ClosedKeys}
    (hkeys : ClosedKeyShape S n keys) (strategy : BooleanStrategy) (fuel : ℕ)
    (trace : MultiHopTrace) :
    runMultiHop.go (fun C bits => C.eval Boolean.interpretation bits 0)
      (fun w => (closedScheme S).encrypt n w.1) (fun w => (closedScheme S).evaluate n w.1)
      n strategy (closedKeyWords S n keys) fuel trace =
    runMultiHop.go (fun C bits => NandCircuit.eval C bits 0)
      (fun k b => (S.closedEnc n k.pk b).run) (fun k C cs => (S.closedEval n k.evk C cs).run)
      n (compileStrategy S strategy) keys fuel trace := by
  induction fuel generalizing trace with
  | zero =>
    simp only [runMultiHop.go, compileStrategy, Option.isNone_map]
  | succ fuel ih =>
    unfold runMultiHop.go
    simp only [compileStrategy]
    rcases hreq : strategy n (closedKeyWords S n keys) (trace.outputs.map Prod.fst) with _ | req
    · rfl
    · cases req with
      | encrypt b =>
        simp only [Option.map_some, compileRequest]
        rw [closedScheme_encrypt_on_key S n hkeys]
        congr 1
        funext c
        exact ih _
      | evaluate C operands =>
        simp only [Option.map_some, compileRequest]
        rw [closedScheme_evaluate_on_key S n hkeys]
        congr 1
        funext c
        rw [closedCircuit_eval]
        exact ih _

private noncomputable def encodeResult (S : LevelledSetup) (n : ℕ)
    (result : ClosedKeys × MultiHopTrace) : (List Bool × List Bool) × MultiHopTrace :=
  (closedKeyWords S n result.1, result.2)

private theorem eval_fheMultiHopRun_eq (ha : Statements.lem_admissible) (S : LevelledSetup)
    (n : ℕ) (strategy : BooleanStrategy) (fuel : ℕ) :
    ProbComp.eval (fheMultiHopRun (closedScheme S) n strategy fuel) =
      (ProbComp.eval (S.closedMultiHopRun n (compileStrategy S strategy) fuel)).map
        (encodeResult S n) := by
  simp only [fheMultiHopRun, LevelledSetup.closedMultiHopRun, runMultiHop,
    closedScheme, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, PMF.map_bind,
    Function.comp_def, ProbComp.eval_pure, PMF.pure_map]
  apply PMF.bind_congr_on_support
  intro keys hkeys
  have hg := multiHop_go_eq S n (closedKeyShape_of_mem ha S n hkeys) strategy fuel
    ⟨[], 0, false⟩
  rw [show ProbComp.eval (runMultiHop.go
      (fun C bits => C.eval Boolean.interpretation bits 0)
      (fun k b => (S.closedEnc n (closedPublicOfWord S n k.1) b).run)
      (fun k C cs => (S.closedEval n (closedEvkOfWord S n k.1) ⟨C.1, closedCircuit C.2⟩ cs).run)
      n strategy (closedKeyWords S n keys) fuel ⟨[], 0, false⟩) = _ from congrArg ProbComp.eval hg]
  rfl

private theorem closedRun_key_mem (S : LevelledSetup) (n : ℕ) (strategy : BooleanStrategy)
    (fuel : ℕ) {result : ClosedKeys × MultiHopTrace}
    (h : result ∈ (ProbComp.eval (S.closedMultiHopRun n (compileStrategy S strategy) fuel)).support) :
    result.1 ∈ (ProbComp.eval (S.closedKeyGen n).run).support := by
  simp only [LevelledSetup.closedMultiHopRun, runMultiHop, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨keys, hkeys, _, _, rfl⟩ := h
  exact hkeys

private theorem eval_fheMultiHop_score_eq (ha : Statements.lem_admissible) (S : LevelledSetup)
    (n : ℕ) (strategy : BooleanStrategy) (fuel : ℕ)
    {scoreWord : (List Bool × List Bool) × MultiHopTrace → Bool}
    {scoreClosed : ClosedKeys × MultiHopTrace → Bool}
    (hscore : ∀ result,
      ClosedKeyShape S n result.1 → scoreWord (encodeResult S n result) = scoreClosed result) :
    ProbComp.eval (do pure (scoreWord (← fheMultiHopRun (closedScheme S) n strategy fuel))) =
      ProbComp.eval (do pure (scoreClosed (← S.closedMultiHopRun n (compileStrategy S strategy) fuel))) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_fheMultiHopRun_eq ha, PMF.bind_map]
  apply PMF.bind_congr_on_support
  intro result hr
  change PMF.pure (scoreWord (encodeResult S n result)) = PMF.pure (scoreClosed result)
  rw [hscore result (closedKeyShape_of_mem ha S n (closedRun_key_mem S n strategy fuel hr))]

private theorem closed_error_negligible :
    Negligible (fun n => Real.toNNReal (closedError n)) := by
  unfold closedError
  apply Lib.Reductions.negligible_rpow_neg_of_eventually_mul_logb_le (by norm_num)
  intro M
  filter_upwards [Lib.Reductions.tendsto_logb_two_nat.eventually_ge_atTop M,
    Lib.Reductions.tendsto_logb_two_nat.eventually_ge_atTop 0] with n hn hn₀
  simpa only [pow_two] using mul_le_mul_of_nonneg_right hn hn₀

/-- Transport adaptive, almost-surely stopping strategies and their polynomial evaluation
budgets through the wrapper. -/
theorem closedScheme_multiHop (ha : Statements.lem_admissible) (hm : Statements.lem_multihop)
    (S : LevelledSetup) (hGen : IsLaneCircuitGenerator S.nandGen S.identGen)
    (htests : ∀ᶠ n in atTop, S.Tests n) :
    MultiHopCorrect (closedScheme S) := by
  intro strategy q hq hStops hBound
  have hnegl := closed_error_negligible.polynomiallyBounded_mul
    (hq.add (PolynomiallyBounded.const 1))
  apply negligible_of_eventually_le hnegl
  filter_upwards [htests] with n hn
  let wrapped := fheMultiHopRun (closedScheme S) n strategy
  let compiled := S.closedMultiHopRun n (compileStrategy S strategy)
  have hstop : MultiHopTrace.Stops compiled := by
    have hs := hStops n
    unfold MultiHopTrace.Stops at hs ⊢
    change (⨆ fuel, Game.succProbability (ProbComp.eval (do
      pure (← wrapped fuel).2.stopped))) = 1 at hs
    change (⨆ fuel, Game.succProbability (ProbComp.eval (do
      pure (← compiled fuel).2.stopped))) = 1
    rw [← hs]
    congr 1
    funext fuel
    rw [eval_fheMultiHop_score_eq ha S n strategy fuel
      (scoreWord := fun r => r.2.stopped) (scoreClosed := fun r => r.2.stopped) (fun _ _ => rfl)]
  have hbound : MultiHopTrace.BoundedEvaluations compiled (q n) := by
    intro fuel result hr
    apply hBound n fuel (encodeResult S n result)
    rw [eval_fheMultiHopRun_eq ha S n strategy fuel]
    rw [PMF.support_map, Set.mem_image]
    exact ⟨result, hr, rfl⟩
  have herr := (hm S hGen n (q n) hn (compileStrategy S strategy) hstop hbound).2
  have hErrEq :
      MultiHopTrace.errorProbability wrapped (fun k => (closedScheme S).decrypt n k.2) =
      MultiHopTrace.errorProbability compiled (fun k => S.closedDec n k.sk) := by
    unfold MultiHopTrace.errorProbability
    congr 1
    funext fuel
    simp only [Experiment.succProbability]
    rw [eval_fheMultiHop_score_eq ha S n strategy fuel
      (scoreWord := fun r => r.2.outputs.any fun (c, b) => (closedScheme S).decrypt n r.1.2 c != b)
      (scoreClosed := fun r => r.2.outputs.any fun (c, b) => S.closedDec n r.1.sk c != b)]
    intro r hs
    simp only [encodeResult, closedScheme_decrypt_on_key S n hs]
  change MultiHopTrace.errorProbability wrapped _ ≤ _
  rw [hErrEq]
  apply NNReal.coe_le_coe.mp
  have hnonneg : 0 ≤ closedError n := by unfold closedError; positivity
  simpa only [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hnonneg] using herr

end LevelledHE.Lib.FHE

end
