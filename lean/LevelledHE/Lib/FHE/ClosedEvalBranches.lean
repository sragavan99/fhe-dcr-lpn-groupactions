module

public import LevelledHE.Lib.FHE.ClosedEvalBranchPrepare
public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly
import LevelledHE.Lib.Samplers.Retry
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! Assemble the three closed Eval branches and clock their machine. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open LevelledHE.Lib.EfficiencyAlt

/-- The total branch program has a machine certificate with a polynomial clock on generated keys. -/
noncomputable def closedEvalBranches (S : LevelledSetup)
    (ordinary : ClosedOrdinaryInput → ProbComp (List Bool)) (a : ClosedEvalInput) :
    ProbComp (List Bool) :=
  if evalSetupPasses S a then
    if evalHasOrdinaryKey S a then ordinary (prepareOrdinaryEval S a)
    else pure (dummyEvalWord S a)
  else pure (clearEvalWord a)

/-- Agreement of the ordinary gate loop with the frozen ordinary Eval law. -/
def ClosedOrdinaryLaw (S : LevelledSetup) (ordinary : ClosedOrdinaryInput → ProbComp (List Bool)) :
    Prop :=
  ∀ (n : ℕ) (d : TransitionData) (m : ℕ) (C : NandCircuit m 1) (cs : List (List Bool)),
    S.Tests n → d.WellFormed (S.tp n) → d.N' = d.N →
    (ordinary (n, d, ⟨m + 2, C⟩, cs)).eval = (S.closedEval n (.key d) ⟨m, C⟩ cs).run.eval

/-- On a generated key, all three machine branches have the wrapper's Eval law. -/
theorem closedEvalBranches_agree (ha : Statements.lem_admissible) (S : LevelledSetup)
    (ordinary : ClosedOrdinaryInput → ProbComp (List Bool)) (hLaw : ClosedOrdinaryLaw S ordinary)
    (a : ClosedEvalInput) (h : a ∈ generatedKeyInputs (closedScheme S)) :
    (closedEvalBranches S ordinary a).eval = (evalOnTuple (closedScheme S) a).eval := by
  classical
  obtain ⟨keys, hshape, hparse⟩ := generatedEvaluationKey_shape ha S h
  change (closedEvalBranches S ordinary a).eval =
    (S.closedEval a.1 (parsedEvaluationKey S a) ⟨a.2.2.1.1, closedCircuit a.2.2.1.2⟩ a.2.2.2).run.eval
  cases hshape with
  | clear ht =>
    have htest : evalSetupPasses S a = false := by
      unfold evalSetupPasses
      exact decide_eq_false ht
    simp only [closedEvalBranches, htest, Bool.false_eq_true, ite_false, ht,
      clearEvalWord, LevelledSetup.closedEval, closedCircuit_eval, DrawComp.run,
      Lib.Samplers.eval_cappedRun, OracleComp.evalWith_pure, ProbComp.eval_pure]
  | dummy ht =>
    have htest : evalSetupPasses S a = true := by
      unfold evalSetupPasses
      exact decide_eq_true ht
    simp only [closedEvalBranches, htest, ite_true, ht,
      evalHasOrdinaryKey, hparse, isOrdinaryKey, Bool.false_eq_true, ite_false, dummyEvalWord,
      LevelledSetup.closedEval, DrawComp.run, Lib.Samplers.eval_cappedRun, OracleComp.evalWith_pure,
      ProbComp.eval_pure]
  | @ordinary p q d ht _ _ _ hsrc hdst hd =>
    have htest : evalSetupPasses S a = true := by
      unfold evalSetupPasses
      exact decide_eq_true ht
    simp only [closedEvalBranches, htest, evalHasOrdinaryKey, hparse, isOrdinaryKey, ite_true,
      prepareOrdinaryEval, ordinaryKeyData]
    exact hLaw a.1 d a.2.2.1.1 (closedCircuit a.2.2.1.2) a.2.2.2 ht hd (hdst.trans hsrc.symm)

/-- Deterministic parsing and compilation precede the ordinary evaluator on its supported input.
Both other branches have strict deterministic polynomial-time certificates. -/
theorem closedEvalBranches_timed
    (ha : Statements.lem_admissible) (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (ordinary : ClosedOrdinaryInput → ProbComp (List Bool)) (q : Polynomial ℕ)
    (hOrd : TidyTimedOn encClosedOrdinaryInput encBits ordinary
      (fun _ : Unit => {a | ClosedOrdinarySupported S a})
      (fun _ a => q.eval (encClosedOrdinaryInput a).length)) :
    ∃ p : Polynomial ℕ, TimedOn encClosedEvalInput encBits (closedEvalBranches S ordinary)
      (fun _ : Unit => generatedKeyInputs (closedScheme S))
      (fun _ a => p.eval (encClosedEvalInput a).length) := by
  let passing : Unit → Set ClosedEvalInput := fun _ =>
    {a | a ∈ generatedKeyInputs (closedScheme S) ∧ S.Tests a.1}
  let keyed : Unit → Set ClosedEvalInput := fun i =>
    {a | a ∈ passing i ∧ evalHasOrdinaryKey S a = true}
  obtain ⟨_, hKeyed⟩ := TidyTimedOn.preprocess_polytime (U := keyed) hOrd
    (prepareOrdinaryEval_polyTime S htable ha) (fun _ a ha' => by
      exact prepareOrdinaryEval_supported ha S ha'.1.1 ha'.1.2 ha'.2)
  obtain ⟨_, hDummy⟩ := TidyTimedOn.of_polyTime (U := fun _ : Unit => Set.univ)
    (dummyEvalWord_polyTime S htable)
  obtain ⟨_, hClear⟩ := TidyTimedOn.of_polyTime (U := fun _ : Unit => Set.univ) clearEvalWord_polyTime
  obtain ⟨_, hPass⟩ := TidyTimedOn.cond_polynomial (U := passing)
    (evalHasOrdinaryKey_polyTime S htable ha) hKeyed hDummy (fun i a h => by
      cases ho : evalHasOrdinaryKey S a <;> simp [keyed, ho, h])
  obtain ⟨p, hp⟩ := TidyTimedOn.cond_polynomial (U := fun _ : Unit => generatedKeyInputs (closedScheme S))
    (evalSetupPasses_polyTime S htable) hPass hClear (fun _ a h => by
      classical
      by_cases ht : S.Tests a.1 <;> simp [evalSetupPasses, ht, passing, h])
  exact ⟨p, hp.toTimedOn⟩

/-- The clocked Eval is strict PPT on every typed input and preserves the wrapper's output law
on every generated public key, for every circuit and list of operands. -/
theorem closedEvalBranches_clock
    (ha : Statements.lem_admissible) (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (ordinary : ClosedOrdinaryInput → ProbComp (List Bool)) (q : Polynomial ℕ)
    (hOrd : TidyTimedOn encClosedOrdinaryInput encBits ordinary
      (fun _ : Unit => {a | ClosedOrdinarySupported S a})
      (fun _ a => q.eval (encClosedOrdinaryInput a).length))
    (hLaw : ClosedOrdinaryLaw S ordinary) :
    ∃ run : ClosedEvalInput → ProbComp (List Bool), IsPPTOn encClosedEvalInput encBits run ∧
      ∀ a ∈ generatedKeyInputs (closedScheme S), (run a).eval = (evalOnTuple (closedScheme S) a).eval := by
  obtain ⟨p, hp⟩ := closedEvalBranches_timed ha S htable ordinary q hOrd
  obtain ⟨run, hPPT, hEq⟩ := Main.timedOn_clock hp
    (g := fun n => (p.sum fun _ c => c) * (n + 1) ^ p.natDegree)
    (by fun_prop) (fun _ _ _ => Main.eval_le_poly_envelope p le_rfl)
  exact ⟨run, hPPT, fun a h => (hEq () a h).trans (closedEvalBranches_agree ha S ordinary hLaw a h)⟩

end LevelledHE.Lib.FHE

end
