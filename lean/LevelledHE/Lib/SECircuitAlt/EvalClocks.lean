module

public import LevelledHE.Lib.SEInfraAlt.EvalKeyDecode
public import LevelledHE.Lib.SEInfraAlt.EvalCircuitCode
import LevelledHE.Lib.SECircuitAlt.EvalClear
import LevelledHE.Lib.SECircuitAlt.EvalWords
import LevelledHE.Lib.SELevelled.WrapperEval
import LevelledHE.Proofs.lem_se_param_cost
import LevelledHE.Lib.Efficiency.Timing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.PPT.Capture

@[expose] public section

namespace LevelledHE.Lib.SECircuitAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime SEInfraAlt

abbrev OrdinaryEvalInput := ℕ × SE.EvalKey × SEEvalCircuit × List (List Bool)
abbrev encOrdinaryEvalInput : OrdinaryEvalInput ↪ List Bool :=
  encProd encUnary (encProd encSEEvalKey (encProd SE.encSchemeCircuit (encList encBits)))

private theorem readEvalKey_eq_none_of_rejected {lam : ℕ} {word : List Bool}
    (h : SELevelled.evalKeyAccepted (lam, word) ≠ true) :
    SE.readEvalKey (SE.params lam) word = none := by
  cases hk : SE.readEvalKey (SE.params lam) word with
  | none => rfl
  | some key => exact (h ((SELevelled.evalKeyAccepted_iff _ _).mpr ⟨key, hk⟩)).elim

/-- The ordinary program needs to agree with the evaluator when setup passes, the key
parses, and its depth suffices. The clear and rejected cases have their exact frozen outputs
and strict deterministic clocks. -/
theorem levelledEval_ppt_of_ordinary {ordinary : OrdinaryEvalInput → ProbComp (List Bool)}
    (hordinary : IsPPTOn encOrdinaryEvalInput encBits ordinary)
    (hlaw : ∀ lam word key (C : SEEvalCircuit) cs,
      SE.SetupTests lam → SE.readEvalKey (SE.params lam) word = some key →
      SE.schemeDepth C.2 ≤ key.L →
      (ordinary (lam, key, C, cs)).eval = (SE.levelledEval lam word C cs).run.eval) :
    IsPPTOn SE.encLevelledEvalInput encBits
      (fun a => (SE.levelledEval a.1 a.2.1 a.2.2.1 a.2.2.2).run) := by
  obtain ⟨_, _, htable, _⟩ := lem_se_param_cost
  have ha := id' (encIn := SE.encLevelledEvalInput)
  have hlam := ha.fst'
  have hword := hlam.prod ha.snd'.fst'
  have hkey := decodeEvalKey_polyTime.comp hword
  have hdepth := unary_le' (schemeDepth_polyTime.comp ha.snd'.snd'.fst')
    (encSEEvalKey_L_polyTime hkey)
  have hvalid := (SELevelled.evalKeyAccepted_polyTime htable).comp hword
  have hsetup := SECircuit.paramTests_at_lambda.comp hlam
  have hzero := (evalZeroWord_polyTime.comp hlam).isPPTOn
  have hclear := (clearEval_polyTime.comp ha.snd'.snd').isPPTOn
  have hp := hordinary.preprocess (hlam.prod (hkey.prod ha.snd'.snd'))
  refine (IsPPTOn.cond hsetup (IsPPTOn.cond hvalid (IsPPTOn.cond hdepth hp hzero) hzero) hclear).congr ?_
  rintro ⟨lam, word, C, cs⟩
  simp only [Function.comp_apply]
  by_cases ht : SE.SetupTests lam
  · have htests : SE.paramsTestsPass lam = true := decide_eq_true ht
    rw [ite_eq_left htests]
    by_cases hvalid : SELevelled.evalKeyAccepted (lam, word) = true
    · obtain ⟨key, hkey'⟩ := (SELevelled.evalKeyAccepted_iff lam word).mp hvalid
      simp only [ite_eq_left hvalid, decodeEvalKey_eq (a := (lam, word)) ht hkey']
      by_cases hd : SE.schemeDepth C.2 ≤ key.L
      · rw [ite_eq_left (decide_eq_true hd)]
        exact hlaw _ _ _ _ _ ht hkey' hd
      · simp only [decide_eq_false hd, Bool.false_eq_true, ite_false,
          SE.levelledEval, htests, ite_true, SE.levelledEvalAt, hkey',
          ite_eq_left (Nat.lt_of_not_ge hd), seDrawRun_pure]
    · have hnone := readEvalKey_eq_none_of_rejected hvalid
      simp only [ite_eq_right hvalid, SE.levelledEval, htests, ite_true,
        SE.levelledEvalAt, hnone, seDrawRun_pure]
  · have htests : SE.paramsTestsPass lam ≠ true := fun h => ht (of_decide_eq_true h)
    simp only [ite_eq_right htests, SE.levelledEval, seDrawRun_pure]

/-- A whole-input Eval certificate supplies both frozen budgets. On generated keys the
encoded input length is controlled by the paper's L17 quantities. -/
theorem levelledEval_clocks_of_ppt
    (h : IsPPTOn SE.encLevelledEvalInput encBits
      (fun a => (SE.levelledEval a.1 a.2.1 a.2.2.1 a.2.2.2).run)) :
    (∃ p : Polynomial ℕ, ∀ P : SE.PrimeSampler,
      TimedOn SE.encLevelledEvalInput encBits
        (fun a => (SE.levelledEval a.1 a.2.1 a.2.2.1 a.2.2.2).run)
        (SE.LevelledEvalSupported P)
        (fun L a => p.eval ((L + 1) ^ 2 * (a.2.2.1.1 + a.2.2.1.2.size + 1) * (a.1 + 1)))) ∧
    (∃ p : Polynomial ℕ,
      TimedOn SE.encLevelledEvalInput encBits
        (fun a => (SE.levelledEval a.1 a.2.1 a.2.2.1 a.2.2.2).run)
        (fun _ : Unit => {a | ∃ key, SE.readEvalKey (SE.params a.1) a.2.1 = some key})
        (fun _ a => p.eval (SE.encLevelledEvalInput a).length)) := by
  constructor
  · obtain ⟨q, hq⟩ := encLevelledEvalInput_length_le
    obtain ⟨p, clock, hclock, hbound⟩ := Efficiency.timedOn_of_isPPTOn h
      (U := fun i : SE.PrimeSampler × ℕ => SE.LevelledEvalSupported i.1 i.2)
      (size := fun i a => (i.2 + 1) ^ 2 * (a.2.2.1.1 + a.2.2.1.2.size + 1) * (a.1 + 1))
      ⟨q, fun i a ha => hq i.1 i.2 a ha⟩
    exact ⟨p, fun P => ⟨clock, hclock, fun L a ha => hbound (P, L) a ha⟩⟩
  · exact Efficiency.timedOn_of_isPPTOn h ⟨Polynomial.X, fun _ _ _ => by rw [Polynomial.eval_X]⟩

end LevelledHE.Lib.SECircuitAlt

end
