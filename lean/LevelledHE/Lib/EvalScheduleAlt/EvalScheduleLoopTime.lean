module

public import LevelledHE.Lib.EvalScheduleAlt.EvalScheduleLoopBounds
public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly
import Cslib.Foundations.Data.Polynomial.Monotone

/-! The supported clock for Eval's serial action loop and its final readout. -/

/-! Adapted from the first version’s `Lib/EfficiencyAlt/EvalScheduleLoopTime.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.EvalScheduleAlt

open Cslib Cslib.Probability Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open LevelledHE.Lib.EfficiencyAlt

/-- A reusable lane phase, whose clock is polynomial on each supported lane request. -/
def EvalLaneMachine (S : LevelledSetup) : Prop :=
  ∃ p : Polynomial ℕ, TidyTimedOn encLaneInput encNat (preparedLane S)
    (fun _ : Unit => {a | LaneSupported S a}) (fun _ a => p.eval (encLaneInput a).length)

private theorem evalLoopStep_tidy (S : LevelledSetup) (hLane : EvalLaneMachine S) :
    ∃ p : Polynomial ℕ, TidyTimedOn encEvalLoopState encEvalLoopState (runEvalLoopStep S)
      (fun _ : Unit => {x | EvalLoopSupported S x})
      (fun _ x => p.eval (encEvalLoopState x).length) := by
  let V : Unit → Set EvalLoopState := fun _ => {x | LaneSupported S (evalLoopLaneInput x)}
  obtain ⟨_, hLane⟩ := hLane
  obtain ⟨q, hRead⟩ := hLane.preprocess_polytime (U := V) evalLoop_laneInput_polytime
    (fun _ _ hx => hx)
  obtain ⟨r, hPair⟩ := hRead.pair (ComputableInPolyTime.id' (encIn := encEvalLoopState))
  have hPair' : TidyTimedOn encEvalLoopState (encProd encEvalLoopState encNat)
      (fun x => (fun c => (x, c)) <$> preparedLane S (evalLoopLaneInput x)) V
      (fun _ x => (r + q).eval (encEvalLoopState x).length) := by
    simpa only [Polynomial.eval_add] using hPair
  obtain ⟨_, hYes⟩ := hPair'.map_polytime storeEvalLoopStep_polytime
  have hNo : ComputableInPolyTime (fun x => storeEvalLoopStep x 0) encEvalLoopState encEvalLoopState :=
    storeEvalLoopStep_polytime.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0))
  obtain ⟨_, hNo⟩ := TidyTimedOn.of_polyTime (U := fun _ : Unit => Set.univ) hNo
  obtain ⟨r', hr'⟩ := TidyTimedOn.cond_polynomial
    (U := fun _ : Unit => {x | EvalLoopSupported S x}) evalLoop_isLane_polytime hYes hNo (by
      intro i x hx
      cases h : isLaneAction x.next
      · simp
      · simp only [ite_true]
        exact hx h)
  refine ⟨r', hr'.congr fun x => ?_⟩
  cases h : isLaneAction x.next <;> simp [runEvalLoopStep, h, Functor.map_map]

private theorem encEvalLoopState_ne_nil (x : EvalLoopState) : encEvalLoopState x ≠ [] := by
  apply List.ne_nil_of_length_pos
  change 0 < (encProd encEvalActionPlan (encProd (encList encEvalAction) encEvalActionState)
    (x.plan, x.pending, x.bundles)).length
  simp only [length_encProd]
  omega

private def EvalLoopStartSupported (S : LevelledSetup) (x : EvalLoopState) : Prop :=
  x = x.plan.loopStart ∧ EvalPlanSupported S x.plan

/-- The countdown compiler bounds every round by the bound on the size of the corresponding
action prefix. -/
private theorem evalLoop_iterate_tidy (S : LevelledSetup) (hLane : EvalLaneMachine S) :
    ∃ p : Polynomial ℕ, TidyTimedOn encEvalLoopState encEvalLoopState
      (fun x => OracleComp.iterate x.remaining (runEvalLoopStep S) x)
      (fun _ : Unit => {x | EvalLoopStartSupported S x})
      (fun _ x => p.eval (encEvalLoopState x).length) := by
  obtain ⟨p, tStep, hStep, hp⟩ := evalLoopStep_tidy S hLane
  obtain ⟨c, d, hTest⟩ := (IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Empty)
    evalLoopTest_polytime).exists_tidy_clock
  obtain ⟨time, htime, hbound⟩ := tidy_countdown hStep encEvalLoopState_ne_nil hTest
    (runEvalLoopStep_remaining S)
  let C := Polynomial.C (R := ℕ)
  let X := Polynomial.X (R := ℕ)
  let B := evalLoopSizeBound
  let R := (C 2 * (C c * (X + 1) ^ d) + p).comp B
  refine ⟨(X + 1) * (R + C 10 * B + C 33) + C 8 * B + C 17, time, htime, ?_⟩
  intro i x hx
  have hx' : EvalLoopStartSupported S x := hx
  obtain ⟨he, hs⟩ := hx'
  let plan := x.plan
  have hstart : x = plan.loopStart := he
  have hplan : EvalPlanSupported S plan := hs
  simp only [hstart]
  let n := (encEvalLoopState plan.loopStart).length
  have hall : ∀ j ≤ plan.loopStart.remaining,
      ∀ y ∈ (ProbComp.eval (OracleComp.iterate j (runEvalLoopStep S) plan.loopStart)).support,
        2 * (c * ((encEvalLoopState y).length + 1) ^ d) + tStep y ≤ R.eval n ∧
          (encEvalLoopState y).length ≤ B.eval n := by
    intro j hj y hy
    obtain ⟨hyS, hyL⟩ := evalLoop_prefix_supported S plan hplan hj hy
    refine ⟨?_, hyL⟩
    have htimeY := hp () y hyS
    have hTestY : c * ((encEvalLoopState y).length + 1) ^ d ≤
        c * (B.eval n + 1) ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hyL 1) d)
    simp only [R, C, X, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hTestY)
      (htimeY.trans (Polynomial.eval_mono _ hyL))
  refine (hbound plan.loopStart (R.eval n) (B.eval n) hall).trans ?_
  simp only [X, C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right plan.loopStart_actions_length_le 1)

/-- The loop and readout give the ordinary Eval plan a clock polynomial in the encoded plan. -/
theorem runEvalActionPlan_tidy (S : LevelledSetup) (hLane : EvalLaneMachine S) :
    ∃ p : Polynomial ℕ, TidyTimedOn encEvalActionPlan encBits (runEvalActionPlan S)
      (fun _ : Unit => {p | EvalPlanSupported S p})
      (fun _ a => p.eval (encEvalActionPlan a).length) := by
  obtain ⟨_, hLoop⟩ := evalLoop_iterate_tidy S hLane
  obtain ⟨_, hFinish⟩ := hLoop.map_polytime evalLoopFinish_polytime
  obtain ⟨p, hp⟩ := hFinish.preprocess_polytime
    (U := fun _ : Unit => {p | EvalPlanSupported S p}) evalLoopStart_polytime
    (fun _ p hp => show EvalLoopStartSupported S p.loopStart from ⟨rfl, hp⟩)
  refine ⟨p, hp.congr fun a => congrArg ProbComp.eval ?_⟩
  rw [runEvalActionPlan_eq_countdown]
  change _ <$> OracleComp.iterate a.actions.length (runEvalLoopStep S) ⟨a, a.actions, a.entry⟩ = _
  simp only [EvalActionPlan.loopStart, runEvalLoop_prefix S a a.entry a.actions le_rfl,
    Functor.map_map]

end LevelledHE.Lib.EvalScheduleAlt

end
