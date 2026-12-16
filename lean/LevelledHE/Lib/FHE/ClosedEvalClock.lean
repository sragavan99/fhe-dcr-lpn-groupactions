module

public import LevelledHE.Lib.FHE.ClosedWrapper
public import LevelledHE.Lib.Main.Clock
import CslibFrontier.Probability.PMF.Bind

/-! Clocking Eval preserves the whole transcript law on keys produced by KeyGen. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Crypto Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

abbrev ClosedEvalInput :=
  ℕ × List Bool × (Σ m, Circuit Boolean.signature m 1) × List (List Bool)

abbrev encClosedEvalInput : ClosedEvalInput ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits)))

/-- Eval's support condition concerns the generated public key. Every circuit and list of
operand words is allowed. -/
def generatedKeyInputs (E : Homomorphic.Scheme) : Set ClosedEvalInput :=
  {a | ∃ sk, (a.2.1, sk) ∈ (ProbComp.eval (E.keyGen a.1)).support}

def evalOnTuple (E : Homomorphic.Scheme) (a : ClosedEvalInput) : ProbComp (List Bool) :=
  E.evaluate a.1 a.2.1 a.2.2.1 a.2.2.2

def withEvaluator (E : Homomorphic.Scheme) (run : ClosedEvalInput → ProbComp (List Bool)) :
    Homomorphic.Scheme :=
  { E with evaluate := fun n pk C cs => run (n, pk, C, cs) }

private theorem eval_go_withEvaluator (E : Homomorphic.Scheme)
    (run : ClosedEvalInput → ProbComp (List Bool))
    (hRun : ∀ a ∈ generatedKeyInputs E, ProbComp.eval (run a) = ProbComp.eval (evalOnTuple E a))
    (n : ℕ) (keys : List Bool × List Bool) (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support)
    (strategy : MultiHopStrategy (fun m => Circuit Boolean.signature m 1) (List Bool × List Bool))
    (fuel : ℕ) (trace : MultiHopTrace) :
    ProbComp.eval (runMultiHop.go (fun C bits => C.eval Boolean.interpretation bits 0)
      (fun ks => E.encrypt n ks.1) (fun ks => (withEvaluator E run).evaluate n ks.1)
      n strategy keys fuel trace) =
    ProbComp.eval (runMultiHop.go (fun C bits => C.eval Boolean.interpretation bits 0)
      (fun ks => E.encrypt n ks.1) (fun ks => E.evaluate n ks.1)
      n strategy keys fuel trace) := by
  induction fuel generalizing trace with
  | zero => rfl
  | succ k ih =>
    unfold runMultiHop.go
    dsimp only
    rcases hReq : strategy n keys (trace.outputs.map Prod.fst) with _ | req
    · rfl
    · cases req with
      | encrypt b =>
        simp only [ProbComp.eval_bind]
        congr 1
        funext c
        exact ih _
      | evaluate C operands =>
        simp only [ProbComp.eval_bind, withEvaluator]
        let cs := List.ofFn fun i => trace.outputs[(operands i).val]'(by
          simpa using (operands i).isLt) |>.1
        have h := hRun (n, keys.1, ⟨_, C⟩, cs) ⟨keys.2, hkeys⟩
        change (ProbComp.eval (run (n, keys.1, ⟨_, C⟩, cs))).bind _ =
          (ProbComp.eval (E.evaluate n keys.1 ⟨_, C⟩ cs)).bind _
        rw [h, evalOnTuple]
        congr 1
        funext c
        exact ih _

private theorem eval_fheMultiHopRun_withEvaluator (E : Homomorphic.Scheme)
    (run : ClosedEvalInput → ProbComp (List Bool))
    (hRun : ∀ a ∈ generatedKeyInputs E, ProbComp.eval (run a) = ProbComp.eval (evalOnTuple E a))
    (n : ℕ) (strategy : MultiHopStrategy (fun m => Circuit Boolean.signature m 1)
      (List Bool × List Bool)) (fuel : ℕ) :
    ProbComp.eval (fheMultiHopRun (withEvaluator E run) n strategy fuel) =
      ProbComp.eval (fheMultiHopRun E n strategy fuel) := by
  simp only [fheMultiHopRun, runMultiHop, ProbComp.eval_bind, ProbComp.eval_pure, withEvaluator]
  apply PMF.bind_congr_on_support
  intro keys hkeys
  exact congrArg (fun law => law.bind (fun trace => PMF.pure (keys, trace)))
    (eval_go_withEvaluator E run hRun n keys hkeys strategy fuel ⟨[], 0, false⟩)

/-- Generated-key agreement suffices for adaptive correctness, including strategies that see
the secret key and that reuse any previously produced occurrence. -/
theorem multiHopCorrect_withEvaluator (E : Homomorphic.Scheme)
    (run : ClosedEvalInput → ProbComp (List Bool))
    (hRun : ∀ a ∈ generatedKeyInputs E, ProbComp.eval (run a) = ProbComp.eval (evalOnTuple E a))
    (hE : MultiHopCorrect E) : MultiHopCorrect (withEvaluator E run) := by
  intro strategy q hq hStops hBudget
  have hr n fuel := eval_fheMultiHopRun_withEvaluator E run hRun n strategy fuel
  have hStops' : ∀ n, MultiHopTrace.Stops (fheMultiHopRun E n strategy) := by
    intro n
    have hs := hStops n
    simp only [MultiHopTrace.Stops, Experiment.succProbability, ProbComp.eval_bind, hr] at hs ⊢
    exact hs
  have hBudget' : ∀ n, MultiHopTrace.BoundedEvaluations (fheMultiHopRun E n strategy) (q n) := by
    intro n fuel result hresult
    apply hBudget n fuel result
    rwa [hr]
  have he := hE strategy q hq hStops' hBudget'
  simp only [MultiHopTrace.errorProbability, Experiment.succProbability, ProbComp.eval_bind, hr]
    at he ⊢
  simpa only [withEvaluator] using he

end LevelledHE.Lib.FHE

end
