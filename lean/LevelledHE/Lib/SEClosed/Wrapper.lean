module

public import LevelledHE.Lib.SEClosed.Translation
public import LevelledHE.Lib.SEClosed.Keys
import LevelledHE.Lib.SELevelled.Distribution
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Circuits Cslib.Probability Lib.SELevelled

/-- The D6 public word concatenates the public and evaluation keys. -/
def encodeKeys (keys : SE.ClosedKeys) : List Bool × List Bool :=
  (keys.pk ++ keys.evk, keys.sk)

theorem closedScheme_encrypt_on_key (P : SE.PrimeSampler) {lam : ℕ} {keys : SE.ClosedKeys}
    (hkey : keys ∈ (SE.closedKeyGen P lam).eval.support) (b : Bool) :
    (SE.closedScheme P).encrypt lam (encodeKeys keys).1 b = (SE.freshEnc lam keys.pk b).run := by
  change (SE.freshEnc lam ((keys.pk ++ keys.evk).take (1 + 12 * (SE.params lam).t)) b).run = _
  by_cases ht : SE.SetupTests lam
  · rcases closedKeyGen_supported P ht hkey with rfl | ⟨key, _, rfl⟩
    · change (SE.freshEnc lam ([false, false].take (1 + 12 * (SE.params lam).t)) b).run =
        (SE.freshEnc lam [false] b).run
      have hlen : [false, false].length ≤ 1 + 12 * (SE.params lam).t := by
        have ht64 := ht.t_ge
        simp only [List.length_cons, List.length_nil]
        omega
      simp only [List.take_of_length_le hlen, SE.freshEnc, testsPass_of_tests ht, ite_true,
        SE.freshEncAt, SE.readPublicKey, SE.ordinaryKeyHeader, List.headD_cons, Bool.false_and,
        Bool.false_eq_true, ite_false]
    · have hlen : key.words.pk.length = 1 + 12 * (SE.params lam).t :=
        length_publicKeyWord _ _
      rw [List.take_left' hlen]
  · have hfalse : SE.paramsTestsPass lam = false := decide_eq_false ht
    simp only [SE.freshEnc, hfalse, Bool.false_eq_true, ite_false]

theorem closedScheme_evaluate_on_key (P : SE.PrimeSampler) {lam : ℕ} {keys : SE.ClosedKeys}
    (hkey : keys ∈ (SE.closedKeyGen P lam).eval.support)
    (C : Σ m, Circuit Boolean.signature m 1) (cs : List (List Bool)) :
    (SE.closedScheme P).evaluate lam (encodeKeys keys).1 C cs =
      (SE.closedEval lam keys.evk ⟨C.1, SE.schemeOfBoolean C.2⟩ cs).run := by
  change (SE.closedEval lam ((keys.pk ++ keys.evk).drop (1 + 12 * (SE.params lam).t))
    ⟨C.1, SE.schemeOfBoolean C.2⟩ cs).run = _
  by_cases ht : SE.SetupTests lam
  · rcases closedKeyGen_supported P ht hkey with rfl | ⟨key, _, rfl⟩
    · change (SE.closedEval lam ([false, false].drop (1 + 12 * (SE.params lam).t))
        ⟨C.1, SE.schemeOfBoolean C.2⟩ cs).run =
        (SE.closedEval lam [false] ⟨C.1, SE.schemeOfBoolean C.2⟩ cs).run
      have hlen : [false, false].length ≤ 1 + 12 * (SE.params lam).t := by
        have ht64 := ht.t_ge
        simp only [List.length_cons, List.length_nil]
        omega
      rw [List.drop_of_length_le hlen]
      have hnone₀ : SE.readClosedEvaluationKey (SE.params lam).toTransitionParams
          (SE.params lam).J [] = none := by simp [SE.readClosedEvaluationKey, SE.ordinaryKeyHeader]
      have hnone₁ : SE.readClosedEvaluationKey (SE.params lam).toTransitionParams
          (SE.params lam).J [false] = none := by simp [SE.readClosedEvaluationKey, SE.ordinaryKeyHeader]
      simp only [SE.closedEval, testsPass_of_tests ht, ite_true, SE.closedEvalAt, hnone₀, hnone₁]
    · have hlen : key.words.pk.length = 1 + 12 * (SE.params lam).t :=
        length_publicKeyWord _ _
      rw [List.drop_left' hlen]
  · have hfalse : SE.paramsTestsPass lam = false := decide_eq_false ht
    simp only [SE.closedEval, hfalse, Bool.false_eq_true, ite_false]

abbrev BooleanStrategy :=
  MultiHopStrategy (fun m => Circuit Boolean.signature m 1) (List Bool × List Bool)

def compileRequest {k : ℕ} :
    MultiHopRequest (fun m => Circuit Boolean.signature m 1) k →
      MultiHopRequest SE.SchemeCircuit k
  | .encrypt b => .encrypt b
  | .evaluate C operands => .evaluate (SE.schemeOfBoolean C) operands

/-- The compiled strategy sees the same key words and uses the same ciphertext occurrences. -/
noncomputable def compileStrategy (strategy : BooleanStrategy) : MultiHopStrategy SE.SchemeCircuit SE.ClosedKeys :=
  fun n keys transcript => (strategy n (encodeKeys keys) transcript).map compileRequest

private theorem go_eq (P : SE.PrimeSampler) (lam : ℕ) {keys : SE.ClosedKeys}
    (hkeys : keys ∈ (SE.closedKeyGen P lam).eval.support) (strategy : BooleanStrategy)
    (fuel : ℕ) (trace : MultiHopTrace) :
    runMultiHop.go (fun C bits => C.eval Boolean.interpretation bits 0)
      (fun w => (SE.closedScheme P).encrypt lam w.1) (fun w => (SE.closedScheme P).evaluate lam w.1)
      lam strategy (encodeKeys keys) fuel trace =
    runMultiHop.go (fun C bits => C.eval SE.schemeInterpretation bits 0)
      (fun k b => (SE.freshEnc lam k.pk b).run) (fun k C cs => (SE.closedEval lam k.evk C cs).run)
      lam (compileStrategy strategy) keys fuel trace := by
  induction fuel generalizing trace with
  | zero => simp only [runMultiHop.go, compileStrategy, Option.isNone_map]
  | succ fuel ih =>
    unfold runMultiHop.go
    simp only [compileStrategy]
    rcases hreq : strategy lam (encodeKeys keys) (trace.outputs.map Prod.fst) with _ | req
    · rfl
    · cases req with
      | encrypt b =>
        simp only [Option.map_some, compileRequest]
        rw [closedScheme_encrypt_on_key P hkeys]
        congr 1
        funext c
        exact ih _
      | evaluate C operands =>
        simp only [Option.map_some, compileRequest]
        rw [closedScheme_evaluate_on_key P hkeys]
        congr 1
        funext c
        rw [schemeOfBoolean_eval]
        exact ih _

/-- The raw closed trace is re-encoded by pairing the concatenated public word and the
unchanged secret word, as in Part I's `eval_fheMultiHopRun_eq`. -/
def encodeResult (r : SE.ClosedKeys × MultiHopTrace) : (List Bool × List Bool) × MultiHopTrace :=
  (encodeKeys r.1, r.2)

theorem eval_fheMultiHopRun_eq (P : SE.PrimeSampler) (lam : ℕ)
    (strategy : BooleanStrategy) (fuel : ℕ) :
    (fheMultiHopRun (SE.closedScheme P) lam strategy fuel).eval =
      (SE.closedMultiHopRun P lam (compileStrategy strategy) fuel).eval.map encodeResult := by
  simp only [fheMultiHopRun, SE.closedMultiHopRun, runMultiHop, SE.closedScheme, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, PMF.map_bind, Function.comp_def, ProbComp.eval_pure, PMF.pure_map]
  apply PMF.bind_congr_on_support
  intro keys hkeys
  have hg := go_eq P lam hkeys strategy fuel ⟨[], 0, false⟩
  change (runMultiHop.go (fun C bits => C.eval Boolean.interpretation bits 0)
      (fun w b => (SE.freshEnc lam (w.1.take (1 + 12 * (SE.params lam).t)) b).run)
      (fun w C cs => (SE.closedEval lam (w.1.drop (1 + 12 * (SE.params lam).t))
        ⟨C.1, SE.schemeOfBoolean C.2⟩ cs).run)
      lam strategy (encodeKeys keys) fuel ⟨[], 0, false⟩).eval.bind _ = _
  simp only [SE.closedScheme] at hg
  rw [congrArg ProbComp.eval hg]
  rfl

/-- The two prefix laws have the same score for every test depending on the trace and the raw
secret word. -/
theorem eval_fheMultiHop_score_eq (P : SE.PrimeSampler) (lam : ℕ)
    (strategy : BooleanStrategy) (fuel : ℕ) (score : List Bool → MultiHopTrace → Bool) :
    (show ProbComp Bool from do
      let r ← fheMultiHopRun (SE.closedScheme P) lam strategy fuel
      pure (score r.1.2 r.2)).eval =
    (show ProbComp Bool from do
      let r ← SE.closedMultiHopRun P lam (compileStrategy strategy) fuel
      pure (score r.1.sk r.2)).eval := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_fheMultiHopRun_eq, PMF.bind_map]
  rfl

end LevelledHE.Lib.SEClosed

end
