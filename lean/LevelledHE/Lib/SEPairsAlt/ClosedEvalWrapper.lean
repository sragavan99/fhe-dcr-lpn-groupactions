module

public import LevelledHE.Lib.SEClosed.EvalBranches
import LevelledHE.Lib.SECircuit.KeyWordTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.PPT.Capture

@[expose] public section

namespace LevelledHE.Lib.SEPairsAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Lib.SEClosed

/-- An ordinary evaluator on parsed inputs yields a strict polynomial-time
evaluator on raw inputs, with the frozen clear and malformed-key branches. -/
theorem closedEval_ppt_of_ordinary
    (ordinary : (ℕ × SE.TransitionData × (Σ m, SE.SchemeCircuit m) × List (List Bool)) →
      ProbComp (List Bool))
    (hordinary : IsPPTOn
      (encProd encUnary (encProd SE.encSETransitionData
        (encProd SE.encSchemeCircuit (encList encBits)))) encBits ordinary)
    (hLaw : ∀ lam evk C cs d, SE.SetupTests lam →
      SE.readClosedEvaluationKey (SE.params lam).toTransitionParams (SE.params lam).J evk = some d →
      (ordinary (lam, d, C, cs)).eval = (SE.closedEval lam evk C cs).run.eval) :
    IsPPTOn SE.encClosedEvalInput encBits
      (fun a => (SE.closedEval a.1 a.2.1 a.2.2.1 a.2.2.2).run) := by
  have ha := id' (encIn := SE.encClosedEvalInput)
  have hpass := SECircuit.paramTests_at_lambda.comp ha.fst'
  have hkey := evalKeyFields_polyTime.comp (ha.fst'.prod ha.snd'.fst')
  have hdata := hkey.optionGetDWithInput (const (encOut := SE.encSETransitionData) ⟨0, []⟩)
  have hprepared := ha.fst'.prod (hdata.prod ha.snd'.snd')
  have hordinary' := hordinary.preprocess hprepared
  refine (IsPPTOn.cond hpass
    (IsPPTOn.cond hkey.optionIsSome hordinary' dummyEvalWord_polyTime.isPPTOn)
    clearEvalWord_polyTime.isPPTOn).congr ?_
  rintro ⟨lam, evk, C, cs⟩
  by_cases ht : SE.SetupTests lam
  · have hpass : SE.paramsTestsPass lam = true := decide_eq_true ht
    cases hread : SE.readClosedEvaluationKey (SE.params lam).toTransitionParams (SE.params lam).J evk with
    | none =>
      simp only [Function.comp_apply, hpass, ite_true, evalKeyFields, hread, Option.isSome_none,
        Bool.false_eq_true, ite_false, dummyEvalWord_eq, SE.closedEval, SE.closedEvalAt,
        SE.DrawComp.run, cappedRun, OracleComp.interpret_pure]
    | some d =>
      simpa only [Function.comp_apply, hpass, ite_true, evalKeyFields, hread, Option.isSome_some,
        Option.getD_some] using hLaw lam evk C cs d ht hread
  · have hfail : SE.paramsTestsPass lam = false := decide_eq_false ht
    simp only [Function.comp_apply, hfail, Bool.false_eq_true, ite_false, clearEvalWord,
      SE.closedEval, SE.DrawComp.run, cappedRun, OracleComp.interpret_pure]

end LevelledHE.Lib.SEPairsAlt

end
