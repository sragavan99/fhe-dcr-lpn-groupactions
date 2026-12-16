module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Iteration

/-! An explicit-time conditional for tidy machine phases. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle

/-- A tidy conditional charges the test and the selected branch within its original clock. -/
theorem tidy_cond_of_test {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool} {condition : α → Bool}
    {tTest tYes tNo : α → ℕ} {yes no : α → FunctionOracleComp Operation β}
    (hTest : ComputesTidilyInTimeOn input encBits tTest
      (fun a => (pure (if condition a then [true] else []) : FunctionOracleComp Operation (List Bool))))
    (hYes : ComputesTidilyInTimeOn input output tYes yes)
    (hNo : ComputesTidilyInTimeOn input output tNo no) :
    ComputesTidilyInTimeOn input output
      (fun a => tTest a + (if condition a then tYes a else tNo a) + 10)
      (fun a => if condition a then yes a else no a) := by
  obtain ⟨hOps, _, _, _, tester, hTester⟩ := hTest
  obtain ⟨_, _, _, _, yesMachine, hYesMachine⟩ := hYes
  obtain ⟨_, _, _, _, noMachine, hNoMachine⟩ := hNo
  refine ⟨hOps, _, _, inferInstance, Turing.MultiTapePTM.itePTM tester yesMachine noMachine,
    fun a => ?_⟩
  let word := if condition a then [true] else []
  have hword : tester.ComputesTidily (input a) (tTest a) (pure word) := by
    simpa only [word, encBits, Function.Embedding.coe_refl, id_map] using hTester a
  have hite := Turing.MultiTapePTM.ComputesTidily.ite hword
    (fun _ => hYesMachine a) (fun _ => hNoMachine a)
  cases hc : condition a <;>
    simp only [word, hc, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
      List.length_nil, List.length_singleton] at hite ⊢ <;>
    exact hite.mono (by omega)

/-- A polynomial-time test selects a tidy branch while leaving its explicit clock intact. -/
theorem tidy_cond_polytime {Operation α β : Type} [DecidableEq Operation] [Finite Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool} {condition : α → Bool}
    {tYes tNo : α → ℕ} {yes no : α → FunctionOracleComp Operation β}
    (hCondition : ComputableInPolyTime condition input encBool)
    (hYes : ComputesTidilyInTimeOn input output tYes yes)
    (hNo : ComputesTidilyInTimeOn input output tNo no) :
    ∃ c d, ComputesTidilyInTimeOn input output
      (fun a => c * ((input a).length + 1) ^ d + (if condition a then tYes a else tNo a) + 10)
      (fun a => if condition a then yes a else no a) := by
  have hword := (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
    (fun b : Bool => if b then [true] else [])).comp hCondition
  obtain ⟨c, d, ht⟩ := (IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Operation)
    hword).exists_tidy_clock
  exact ⟨c, d, tidy_cond_of_test ht hYes hNo⟩

theorem finite_support_prob {α : Type} (p : ProbComp α) :
    (ProbComp.eval p).support.Finite := by
  rw [ProbComp.support_eval]
  induction p using OracleComp.induction with
  | pure a => simp [OracleComp.support]
  | query_bind k cont ih =>
    rw [OracleComp.support, OracleComp.supportWith_freeMBind, OracleComp.supportWith_query]
    simpa only [Set.biUnion_univ] using Set.finite_iUnion ih

/-- The maximum of a numeric function over the finite support of a closed program. -/
noncomputable def supportedMax {α : Type} (p : ProbComp α) (f : α → ℕ) : ℕ :=
  (finite_support_prob p).toFinset.sup f

theorem le_supportedMax {α : Type} {p : ProbComp α} {f : α → ℕ} {x : α}
    (h : x ∈ (ProbComp.eval p).support) : f x ≤ supportedMax p f := by
  classical
  exact Finset.le_sup (f := f) ((finite_support_prob p).mem_toFinset.mpr h)

theorem supportedMax_le {α : Type} {p : ProbComp α} {f : α → ℕ} {B : ℕ}
    (h : ∀ x ∈ (ProbComp.eval p).support, f x ≤ B) : supportedMax p f ≤ B := by
  classical
  exact Finset.sup_le fun x hx => h x ((finite_support_prob p).mem_toFinset.mp hx)

private theorem iterate_sample {α : Type} (step : α → ProbComp α) (n : ℕ) (a : α) :
    OracleComp.iterate n (fun a => (ProbOracleComp.sample (step a) : FunctionOracleComp Empty α)) a =
      ProbOracleComp.sample (OracleComp.iterate n step a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [OracleComp.iterate_succ, ih, ProbOracleComp.sample_bind]

/-- Run a closed tidy countdown loop. Its single clock is defined on every typed input, and a
bound on all reachable states of a particular input bounds that same clock. -/
theorem tidy_countdown {σ : Type} {enc : σ ↪ List Bool} {step : σ → ProbComp σ}
    {remaining tTest tStep : σ → ℕ}
    (hStep : ComputesTidilyInTimeOn (Operation := Empty) enc enc tStep
      (fun a => ProbOracleComp.sample (step a))) (hne : ∀ a, enc a ≠ [])
    (hTest : ComputesTidilyInTimeOn (Operation := Empty) enc encBits tTest
      (fun a => pure (if remaining a = 0 then [] else [true])))
    (hdec : ∀ a, 0 < remaining a → ∀ b ∈ (ProbComp.eval (step a)).support,
      remaining b + 1 = remaining a) :
    ∃ time, ComputesTidilyInTimeOn (Operation := Empty) enc enc time
        (fun a => ProbOracleComp.sample (OracleComp.iterate (remaining a) step a)) ∧
      ∀ a R B, (∀ i ≤ remaining a, ∀ x ∈ (ProbComp.eval (OracleComp.iterate i step a)).support,
          2 * tTest x + tStep x ≤ R ∧ (enc x).length ≤ B) →
        time a ≤ (remaining a + 1) * (R + 10 * B + 33) + 8 * B + 17 := by
  classical
  let round := fun a => 2 * tTest a + tStep a
  let clock := fun a => (Finset.range (remaining a + 1)).sup fun i =>
    supportedMax (OracleComp.iterate i step a) round
  let size := fun a => (Finset.range (remaining a + 1)).sup fun i =>
    supportedMax (OracleComp.iterate i step a) (fun x => (enc x).length)
  let inv : σ → ℕ → σ → Prop := fun a i x =>
    x ∈ (ProbComp.eval (OracleComp.iterate i step a)).support
  have hloop := ComputesTidilyInTimeOn.iterate_to_zero (tRound := clock) (L := size)
    hStep hne hTest (by
      intro a ha b hb
      rw [ProbOracleComp.support_sample] at hb
      exact hdec a ha b hb) inv (by
      intro a
      simp [inv]) (by
      intro a i x hi hx y hy
      rw [ProbOracleComp.support_sample] at hy
      change y ∈ (ProbComp.eval (OracleComp.iterate (i + 1) step a)).support
      rw [OracleComp.iterate_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff]
      exact ⟨x, hx, hy⟩) (by
      intro a i x hi hx
      have hi' := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      exact (le_supportedMax hx).trans (Finset.le_sup
        (f := fun j => supportedMax (OracleComp.iterate j step a) round) hi')) (by
      intro a i x hi hx
      have hi' := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      exact (le_supportedMax hx).trans (Finset.le_sup
        (f := fun j => supportedMax (OracleComp.iterate j step a) (fun x => (enc x).length)) hi'))
  refine ⟨fun a => (remaining a + 1) * (clock a + 10 * size a + 33) + 8 * size a + 17, ?_, ?_⟩
  · simpa only [iterate_sample] using hloop
  · intro a R B h
    have hclock : clock a ≤ R := by
      apply Finset.sup_le
      intro i hi
      exact supportedMax_le fun x hx => (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x hx).1
    have hsize : size a ≤ B := by
      apply Finset.sup_le
      intro i hi
      exact supportedMax_le fun x hx => (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x hx).2
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add hclock (Nat.mul_le_mul_left _ hsize)) _))
      (Nat.mul_le_mul_left _ hsize)) _

end LevelledHE.Lib.EfficiencyAlt

end
