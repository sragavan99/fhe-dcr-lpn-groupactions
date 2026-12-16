module

public import LevelledHE.Defs.FHE
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Languages.Probabilistic.Notation

/-! The first bad output in a finite adaptive prefix costs one error term for each evaluation. -/

@[expose] public section

namespace LevelledHE.Lib.ClosedAlt

open Cslib Cslib.Probability

variable {C : ℕ → Type} {Keys : Type}
variable (value : {m : ℕ} → C m → (Fin m → Bool) → Bool)
variable (encrypt : Keys → Bool → ProbComp (List Bool))
variable (evaluate : Keys → (Σ m, C m) → List (List Bool) → ProbComp (List Bool))
variable (n : ℕ) (strategy : MultiHopStrategy C Keys)

private theorem evaluations_le_of_mem_go (keys : Keys) (fuel : ℕ) (trace : MultiHopTrace)
    {r : MultiHopTrace}
    (hr : r ∈ (ProbComp.eval (runMultiHop.go value encrypt evaluate n strategy keys fuel trace)).support) :
    trace.evaluations ≤ r.evaluations := by
  induction fuel generalizing trace with
  | zero =>
    simp only [runMultiHop.go, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst r
    exact le_rfl
  | succ fuel ih =>
    cases hs : strategy n keys (trace.outputs.map Prod.fst) with
    | none =>
      simp only [runMultiHop.go, hs, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hr
      subst r
      exact le_rfl
    | some request =>
      cases request with
      | encrypt b =>
        simp only [runMultiHop.go, hs, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr
        obtain ⟨c, _, hr⟩ := hr
        exact ih {trace with outputs := trace.outputs ++ [(c, b)]} hr
      | evaluate circuit operands =>
        simp only [runMultiHop.go, hs, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr
        obtain ⟨c, _, hr⟩ := hr
        exact (Nat.le_succ _).trans (ih _ hr)

/-- A prefix is bad when one of its ciphertext occurrences fails the goodness predicate. -/
def BadTrace (good : List Bool → Bool → Prop) : Set MultiHopTrace :=
  {r | ∃ c ∈ r.outputs, ¬ good c.1 c.2}

private theorem append_good_notMem (good : List Bool → Bool → Prop) {r : MultiHopTrace}
    (hr : r ∉ BadTrace good) {c : List Bool} {b : Bool} {j : ℕ} :
    good c b → {r with outputs := r.outputs ++ [(c, b)], evaluations := j} ∉ BadTrace good := by
  rintro hb ⟨c', hc', hf⟩
  rcases List.mem_append.mp hc' with hc' | hc'
  · exact hr ⟨c', hc', hf⟩
  · rw [List.mem_singleton] at hc'
    subst c'
    exact hf hb

/-- For a fixed good key, charge the first bad output to the evaluation that produced it. -/
theorem probability_bad_go (keys : Keys) (good : List Bool → Bool → Prop) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hEnc : ∀ b c, c ∈ (ProbComp.eval (encrypt keys b)).support → good c b)
    (hEval : ∀ (m : ℕ) (circuit : C m) (inputs : Fin m → List Bool) (bits : Fin m → Bool),
      (∀ i, good (inputs i) (bits i)) →
        Pr[ProbComp.eval (evaluate keys ⟨m, circuit⟩ (List.ofFn inputs)),
          {c | ¬ good c (value circuit bits)}] ≤ ε)
    (fuel : ℕ) (trace : MultiHopTrace) (budget : ℕ) (hgood : trace ∉ BadTrace good)
    (hbudget : ∀ r ∈ (ProbComp.eval (runMultiHop.go value encrypt evaluate n strategy
      keys fuel trace)).support, r.evaluations ≤ trace.evaluations + budget) :
    Pr[ProbComp.eval (runMultiHop.go value encrypt evaluate n strategy keys fuel trace),
      BadTrace good] ≤ (budget : ℝ) * ε := by
  classical
  have hnonneg (q : ℕ) : 0 ≤ (q : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  induction fuel generalizing trace budget with
  | zero =>
    have hgood' : {trace with stopped := (strategy n keys (trace.outputs.map Prod.fst)).isNone} ∉
        BadTrace good := hgood
    simp only [runMultiHop.go, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
      ite_eq_right hgood', ENNReal.toReal_zero]
    exact hnonneg budget
  | succ fuel ih =>
    cases hs : strategy n keys (trace.outputs.map Prod.fst) with
    | none =>
      have hgood' : {trace with stopped := true} ∉ BadTrace good := hgood
      simp only [runMultiHop.go, hs, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
        ite_eq_right hgood', ENNReal.toReal_zero]
      exact hnonneg budget
    | some request =>
      cases request with
      | encrypt b =>
        simp only [runMultiHop.go, hs, ProbComp.eval_bind] at hbudget ⊢
        refine (PMF.toOuterMeasure_bind_failure_toReal_le _ _ Set.univ _ (hnonneg budget) ?_).trans ?_
        · intro c hc _
          apply ih _ budget (append_good_notMem good hgood (hEnc b c hc))
          intro r hr
          exact hbudget r (by rw [PMF.mem_support_bind_iff]; exact ⟨c, hc, hr⟩)
        · simp
      | @evaluate m circuit operands =>
        simp only [runMultiHop.go, hs, ProbComp.eval_bind] at hbudget ⊢
        let operand (i : Fin m) := trace.outputs.get ⟨(operands i).val, by simpa using (operands i).isLt⟩
        let law := ProbComp.eval (evaluate keys ⟨m, circuit⟩ (List.ofFn fun i => (operand i).1))
        let bit := value circuit (fun i => (operand i).2)
        let next (c : List Bool) : MultiHopTrace :=
          ⟨trace.outputs ++ [(c, bit)], trace.evaluations + 1, trace.stopped⟩
        let kernel := fun c => ProbComp.eval (runMultiHop.go value encrypt evaluate n strategy
          keys fuel (next c))
        change ∀ r ∈ (law.bind kernel).support, r.evaluations ≤ trace.evaluations + budget at hbudget
        change Pr[law.bind kernel, BadTrace good] ≤ _
        have hpos : 1 ≤ budget := by
          obtain ⟨c, hc⟩ := law.support_nonempty
          obtain ⟨r, hr⟩ := (kernel c).support_nonempty
          have hle := evaluations_le_of_mem_go value encrypt evaluate n strategy keys fuel (next c) hr
          have hbound := hbudget r (by rw [PMF.mem_support_bind_iff]; exact ⟨c, hc, hr⟩)
          change trace.evaluations + 1 ≤ r.evaluations at hle
          omega
        have hbad : Pr[law, {c | ¬ good c bit}] ≤ ε := by
          apply hEval m circuit _ _
          intro i
          by_contra hb
          exact hgood ⟨operand i, List.get_mem _ _, hb⟩
        refine (PMF.toOuterMeasure_bind_failure_toReal_le law kernel {c | good c bit} _
          (hnonneg (budget - 1)) ?_).trans ?_
        · intro c hc hcb
          apply ih _ (budget - 1) (append_good_notMem good hgood hcb)
          intro r hr
          have h := hbudget r (by rw [PMF.mem_support_bind_iff]; exact ⟨c, hc, hr⟩)
          change r.evaluations ≤ trace.evaluations + 1 + (budget - 1)
          omega
        · change Pr[law, {c | ¬ good c bit}] + ((budget - 1 : ℕ) : ℝ) * ε ≤ _
          have hb : budget - 1 + 1 = budget := by omega
          conv_rhs => rw [← hb, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          linarith only [hbad]

end LevelledHE.Lib.ClosedAlt

end
