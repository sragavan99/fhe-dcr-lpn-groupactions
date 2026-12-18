module

public import LevelledHE.Defs.SE.ClosedTiming
import LevelledHE.Lib.Samplers.Retry
import LevelledHE.Lib.Lanes.Traversal
import LevelledHE.Lib.SEClosed.Codecs
import Mathlib.Data.List.GetD
import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Probability

private theorem readClosedLanes_take (t nu : ℕ) (bits : List Bool) :
    SE.readClosedLanes t nu (bits.take (8 * t * nu + 1)) = SE.readClosedLanes t nu bits := by
  simp only [SE.readClosedLanes, List.take_take, min_self]

private theorem closedInputBundle_take (t nu N : ℕ) (bits : List Bool) :
    SE.closedInputBundle t nu N (bits.take (8 * t * nu + 1)) =
      SE.closedInputBundle t nu N bits := by
  simp only [SE.closedInputBundle, readClosedLanes_take]

private theorem getD_map_take {α : Type*} (cs : List (List α)) (n i : ℕ) :
    (cs.map (List.take n)).getD i [] = (cs.getD i []).take n := by
  simpa only [List.take_nil] using List.getD_map (l := cs) (d := []) (n := i) (List.take n)

private theorem headD_take_one (c : List Bool) : (c.take 1).headD false = c.headD false := by
  cases c <;> rfl

/-- The actual SE Eval depends only on the prefixes charged in its circuit-size clock.
This follows Part I's `closedEval_take_prefix`. -/
theorem closedEval_take_prefix (lam : ℕ) (evk : List Bool) (C : Σ m, SE.SchemeCircuit m)
    (cs : List (List Bool)) :
    SE.closedEval lam evk C cs =
      SE.closedEval lam evk C (cs.map fun c => c.take (SE.closedEvalPrefix lam)) := by
  cases ht : SE.paramsTestsPass lam
  · simp only [SE.closedEval, SE.closedEvalPrefix, ht, Bool.false_eq_true, ite_false,
      getD_map_take, headD_take_one]
  · cases he : SE.readClosedEvaluationKey (SE.params lam).toTransitionParams (SE.params lam).J evk <;>
      simp only [SE.closedEval, SE.closedEvalAt, SE.closedEvalPrefix, ht, ite_true, he,
        getD_map_take, closedInputBundle_take]

/-- Decryption inspects exactly the same ciphertext prefix as the evaluator. -/
theorem closedDec_take_prefix (lam : ℕ) (sk c : List Bool) :
    SE.closedDec lam sk (c.take (SE.closedEvalPrefix lam)) = SE.closedDec lam sk c := by
  cases ht : SE.paramsTestsPass lam
  · simp only [SE.closedDec, SE.closedEvalPrefix, ht, Bool.false_eq_true, ite_false, headD_take_one]
  · simp only [SE.closedDec, SE.closedDecAt, SE.closedEvalPrefix, ht, ite_true]
    rw [show (SE.params lam).toTransitionParams.t = (SE.params lam).t from rfl, readClosedLanes_take]

private theorem mem_eval_bind {α β : Type} {p : SE.DrawComp α} {f : α → SE.DrawComp β} {x : β} :
    x ∈ (ProbComp.eval (SE.DrawComp.run (p >>= f))).support ↔
      ∃ a ∈ (ProbComp.eval p.run).support, x ∈ (ProbComp.eval (f a).run).support := by
  simp only [SE.DrawComp.run, Lib.Samplers.eval_cappedRun, OracleComp.evalWith_bind,
    PMF.mem_support_bind_iff]

private theorem mem_eval_pure {α : Type} {a x : α} :
    x ∈ (ProbComp.eval (SE.DrawComp.run (pure a))).support ↔ x = a := by
  simp only [SE.DrawComp.run, Lib.Samplers.eval_cappedRun, OracleComp.evalWith_pure,
    PMF.mem_support_pure_iff]

private theorem closedGateBundle_length (p : SE.SchemeParams)
    (pub : SE.TransitionPublic p.toTransitionParams) (inputs : List SE.Pair)
    (ty : NodeType) (operands : List (List SE.Pair)) (count : ℕ)
    {B : List SE.Pair}
    (hB : B ∈ (SE.closedGateBundle p pub inputs ty operands count).run.eval.support) :
    B.length = count := by
  simp only [SE.closedGateBundle, SE.DrawComp.run, Lib.Samplers.eval_cappedRun] at hB
  simpa only [List.length_range] using Lib.Lanes.length_of_mem_evalWith_mapM _ _ _ hB

attribute [local irreducible] SE.closedGateBundle

theorem closedEvalBundles_length (lam : ℕ) (p : SE.SchemeParams)
    (pub : SE.TransitionPublic p.toTransitionParams) {m : ℕ} (C : SE.SchemeCircuit m)
    (inputs : Fin m → List SE.Pair) {B : List SE.Pair}
    (hB : B ∈ (SE.closedEvalBundles lam p pub C inputs).run.eval.support) :
    B.length = p.nu := by
  unfold SE.closedEvalBundles at hB
  obtain ⟨_, _, hB⟩ := mem_eval_bind.mp hB
  exact closedGateBundle_length p pub _ .ident _ p.nu hB

/-- As in Part I's `closedScheme_evaluate_length`, every supported output has the stated width,
including arbitrary keys and ciphertext inputs. -/
theorem closedEval_length (lam : ℕ) (evk : List Bool) (C : Σ m, SE.SchemeCircuit m)
    (cs : List (List Bool)) {c : List Bool} (hc : c ∈ (SE.closedEval lam evk C cs).run.eval.support) :
    c.length = SE.closedCiphertextWidth lam := by
  cases ht : SE.paramsTestsPass lam
  · simp only [SE.closedEval, ht, Bool.false_eq_true, ite_false, mem_eval_pure] at hc
    simp only [hc, SE.closedCiphertextWidth, ht, Bool.false_eq_true, ite_false, List.length_cons,
      List.length_nil]
  · simp only [SE.closedEval, SE.closedCiphertextWidth, ht, ite_true] at hc ⊢
    let p := SE.params lam
    change c ∈ (SE.closedEvalAt lam p evk C cs).run.eval.support at hc
    cases he : SE.readClosedEvaluationKey p.toTransitionParams p.J evk with
    | none =>
      simp only [SE.closedEvalAt, he, mem_eval_pure] at hc
      rw [hc, List.length_replicate]
    | some d =>
      simp only [SE.closedEvalAt, he, mem_eval_bind, mem_eval_pure] at hc
      obtain ⟨B, hB, rfl⟩ := hc
      rw [length_flatMap_pairWord, closedEvalBundles_length lam p _ C.2 _ hB]

/-- Adapt Part I's `closedEvalBound_le_closedError` to the SE target `2^(-v²)`. -/
theorem closedEvalBound_le_closedError (lam σ : ℕ) :
    LevelledHE.closedEvalBound lam (SE.params lam).nu σ ≤ SE.closedError lam := by
  let l := closedLaneIndex σ
  let v : ℝ := logLam lam
  let ν : ℕ := (SE.params lam).nu
  have hcount : ((σ - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ l := by
    have h : σ - 1 ≤ 2 ^ l :=
      (Nat.sub_le _ _).trans ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _))
    exact_mod_cast h
  have hνL : (4096 : ℝ) * (l + v ^ 2 + 1) ≤ nuL lam l := by
    have h : 4096 * (l + logLam lam ^ 2 + 1) ≤ nuL lam l := Nat.le_pow_clog (by decide) _
    have h' := Nat.cast_le (α := ℝ).mpr h
    push_cast at h'
    exact h'
  have hν : (4096 : ℝ) * (v ^ 2 + 1) ≤ ν := by
    have h : 4096 * (logLam lam ^ 2 + 1) ≤ ν := Nat.le_pow_clog (by decide) _
    have h' := Nat.cast_le (α := ℝ).mpr h
    push_cast at h'
    exact h'
  have hlog : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hl : Real.log 2 * (l : ℝ) ≤ l := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg l)
  have hinternal : (2 : ℝ) ^ l * Real.exp (-(nuL lam l : ℝ) / 38) ≤ Real.exp (-(v ^ 2 + 1)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hνL, hl, sq_nonneg v, Nat.cast_nonneg (α := ℝ) l]
  have houtput : Real.exp (-(ν : ℝ) / 38) ≤ Real.exp (-(v ^ 2 + 1)) :=
    Real.exp_le_exp.mpr (by linarith only [hν, sq_nonneg v])
  calc
    LevelledHE.closedEvalBound lam ν σ ≤ Real.exp (-(v ^ 2 + 1)) + Real.exp (-(v ^ 2 + 1)) := by
      refine add_le_add ?_ houtput
      exact (mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le).trans hinternal
    _ = Real.exp (Real.log 2 + -(v ^ 2 + 1)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
      ring
    _ ≤ SE.closedError lam := by
      change _ ≤ (2 : ℝ) ^ (-(v ^ 2))
      rw [Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hlog (sq_nonneg v)
      linarith only [h, hlog]

end LevelledHE.Lib.SEClosed

end
