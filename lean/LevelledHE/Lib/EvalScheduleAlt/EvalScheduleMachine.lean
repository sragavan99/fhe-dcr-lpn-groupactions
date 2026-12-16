module

public import LevelledHE.Lib.EvalScheduleAlt.EvalScheduleLoopTime
import Cslib.Foundations.Data.Polynomial.Monotone

/-! The supported Eval machine and its clock in the size of the frozen efficiency statement. -/

/-! Adapted from the first version’s `Lib/EfficiencyAlt/EvalScheduleMachine.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.EvalScheduleAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open LevelledHE.Lib.EfficiencyAlt

private def evalPreparedIsOrdinary : PreparedEval → Bool
  | .ordinary _ => true
  | .immediate _ => false

private def evalPreparedPlan : PreparedEval → EvalActionPlan
  | .ordinary p => p
  | .immediate _ => ⟨0, 0, 0, 0, 0, ⟨[], [], [], []⟩, ⟨[], [], []⟩, []⟩

private def evalPreparedWord : PreparedEval → List Bool
  | .ordinary _ => []
  | .immediate w => w

private theorem evalPreparedIsOrdinary_polytime :
    ComputableInPolyTime evalPreparedIsOrdinary encPreparedEval encBool := by
  have h := encPreparedEval_elim_polyTime (encE := encBool)
    (const (encIn := encProd encUnit encBits) false)
    (const (encIn := encProd encUnit encEvalActionPlan) true)
  refine (h.comp ((const ()).prod id')).of_enc_eq fun x => ?_
  cases x <;> rfl

private theorem evalPreparedPlan_polytime :
    ComputableInPolyTime evalPreparedPlan encPreparedEval encEvalActionPlan := by
  have h := encPreparedEval_elim_polyTime
    (const (encIn := encProd encUnit encBits) (evalPreparedPlan (.immediate [])))
    (snd encUnit encEvalActionPlan)
  refine (h.comp ((const ()).prod id')).of_enc_eq fun x => ?_
  cases x <;> rfl

private theorem evalPreparedWord_polytime :
    ComputableInPolyTime evalPreparedWord encPreparedEval encBits := by
  have h := encPreparedEval_elim_polyTime (snd encUnit encBits)
    (const (encIn := encProd encUnit encEvalActionPlan) [])
  refine (h.comp ((const ()).prod id')).of_enc_eq fun x => ?_
  cases x <;> rfl

private theorem runPreparedEval_tidy (S : LevelledSetup) (hLane : EvalLaneMachine S) :
    ∃ p : Polynomial ℕ, TidyTimedOn encPreparedEval encBits (runPreparedEval S)
      (fun _ : ℕ => {x | PreparedEvalSupported S x})
      (fun _ x => p.eval (encPreparedEval x).length) := by
  obtain ⟨p, t, ht, hp⟩ := runEvalActionPlan_tidy S hLane
  have hPlan : TidyTimedOn encEvalActionPlan encBits (runEvalActionPlan S)
      (fun _ : ℕ => {p | EvalPlanSupported S p})
      (fun _ a => p.eval (encEvalActionPlan a).length) :=
    ⟨t, ht, fun _ a ha => hp () a ha⟩
  obtain ⟨_, hOrdinary⟩ := hPlan.preprocess_polytime
    (U := fun _ : ℕ => {x | EvalPlanSupported S (evalPreparedPlan x)})
    evalPreparedPlan_polytime (fun _ _ hx => hx)
  obtain ⟨_, hImmediate⟩ := TidyTimedOn.of_polyTime (U := fun _ : ℕ => Set.univ)
    evalPreparedWord_polytime
  obtain ⟨r, hr⟩ := TidyTimedOn.cond_polynomial
    (U := fun _ : ℕ => {x | PreparedEvalSupported S x})
    evalPreparedIsOrdinary_polytime hOrdinary hImmediate (by
      intro i x hx
      cases x with
      | immediate w => simp [evalPreparedIsOrdinary]
      | ordinary p =>
        simp only [evalPreparedIsOrdinary, ite_true]
        exact hx)
  exact ⟨r, hr.congr fun x => by cases x <;> rfl⟩

/-- Eval has the required machine clock once the parameter table and the prepared lane are
certified. The clock holds with the frozen support, including the dummy and clear branches. -/
theorem evalSchedule_timedOn (ha : Statements.lem_admissible) (S : LevelledSetup)
    (hTable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (hLane : EvalLaneMachine S) :
    ∃ p : Polynomial ℕ, TimedOn encEvalInput encBits
      (fun a : EvalInput => (S.eval a.1 a.2.1 a.2.2.1 a.2.2.2).run) S.EvalSupported
      (fun L a => p.eval (evalInputSize L a)) := by
  obtain ⟨_, hPrepared⟩ := runPreparedEval_tidy S hLane
  obtain ⟨p, hp⟩ := hPrepared.preprocess_polytime (U := S.EvalSupported)
    (prepareEval_polytime S hTable) (fun _ _ hx => prepareEval_supported ha S hx)
  have h := hp.congr fun a => congrArg ProbComp.eval (prepareEval_run_eq S a)
  obtain ⟨q, hq⟩ := encEvalInput_length_le ha S
  obtain ⟨t, ht, htime⟩ := h.toTimedOn
  exact ⟨p.comp q, t, ht, fun L a hS => (htime L a hS).trans (by
    change p.eval (encEvalInput a).length ≤ (p.comp q).eval (evalInputSize L a)
    rw [Polynomial.eval_comp]
    exact Polynomial.eval_mono p (hq L a hS))⟩

end LevelledHE.Lib.EvalScheduleAlt

end
