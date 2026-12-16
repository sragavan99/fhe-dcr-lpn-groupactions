module

public import LevelledHE.Lib.Samplers.Retry
public import CslibFrontier.Probability.PMF.BindFailure

/-! The KeyGen dummy event as a union of prime-exhaustion events. -/

@[expose] public section

namespace LevelledHE.Lib.Samplers

open Cslib Cslib.Probability
open scoped ENNReal

private theorem evalWith_drawModulus_failure_le (κ : SamplerRequest → PMF (Option ℕ))
    (t v : ℕ) (ε : ℝ≥0∞) (hκ : ∀ avoid, κ (.prime t v avoid) none ≤ ε) :
    (OracleComp.evalWith κ (drawModulus t v)).toOuterMeasure {none} ≤ 2 * ε := by
  unfold drawModulus drawPrime
  rw [OracleComp.evalWith_bind, OracleComp.evalWith_query, two_mul]
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add _ _ {none} {none} ε ?_).trans ?_
  · rintro (_ | p) _ h
    · exact (h (by simp)).elim
    · rw [OracleComp.evalWith_bind, OracleComp.evalWith_query,
        PMF.toOuterMeasure_bind_apply, tsum_eq_single none]
      · simpa [OracleComp.evalWith_pure, PMF.toOuterMeasure_pure_apply] using hκ (some p)
      · rintro (_ | q) hq
        · exact (hq rfl).elim
        · simp [OracleComp.evalWith_pure, PMF.toOuterMeasure_pure_apply]
  · rw [PMF.toOuterMeasure_apply_singleton]
    exact add_le_add (hκ none) le_rfl

private theorem evalWith_mapM_failure_le {α β γ : Type}
    (κ : SamplerRequest → PMF (Option ℕ)) (l : List α) (f : α → DrawComp β)
    (g : β → Option γ) (ε : ℝ≥0∞)
    (h : ∀ a ∈ l, (OracleComp.evalWith κ (f a)).toOuterMeasure {b | g b = none} ≤ ε) :
    (OracleComp.evalWith κ (l.mapM f)).toOuterMeasure {bs | bs.mapM g = none} ≤
      l.length * ε := by
  induction l with
  | nil => simp [OracleComp.evalWith_pure, PMF.toOuterMeasure_pure_apply]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp only [List.mapM_cons, OracleComp.evalWith_bind, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    rw [add_comm (l.length * ε) ε]
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add _ _ {b | g b = none}
      {bs : List β | bs.mapM g = none} (l.length * ε) ?_).trans (add_le_add ha le_rfl)
    intro b _ hb
    rw [PMF.toOuterMeasure_bind_apply]
    have hb' : g b ≠ none := hb
    have hkernel (bs : List β) : (OracleComp.evalWith κ (pure (b :: bs))).toOuterMeasure
        {xs : List β | xs.mapM g = none} =
        {xs : List β | xs.mapM g = none}.indicator (fun _ => (1 : ℝ≥0∞)) bs := by
      cases hgb : g b with
      | none => exact (hb' hgb).elim
      | some c =>
        cases bs.mapM g <;>
          simp [OracleComp.evalWith_pure, PMF.toOuterMeasure_pure_apply, hgb, Set.indicator_apply]
    have hind (bs : List β) :
        (OracleComp.evalWith κ (l.mapM f)) bs *
          (OracleComp.evalWith κ (pure (b :: bs))).toOuterMeasure {xs : List β | xs.mapM g = none} =
        {xs : List β | xs.mapM g = none}.indicator (OracleComp.evalWith κ (l.mapM f)) bs := by
      rw [hkernel]
      simp [Set.indicator_apply]
    rwa [tsum_congr hind, ← PMF.toOuterMeasure_apply]

private theorem evalWith_mapM_drawModulus_failure_le (κ : SamplerRequest → PMF (Option ℕ))
    (t v n : ℕ) (ε : ℝ≥0∞) (hκ : ∀ avoid, κ (.prime t v avoid) none ≤ ε) :
    (OracleComp.evalWith κ ((List.range n).mapM fun _ => drawModulus t v)).toOuterMeasure
      {bs | bs.mapM id = none} ≤ n * (2 * ε) := by
  simpa only [List.length_range] using evalWith_mapM_failure_le κ (List.range n)
    (fun _ => drawModulus t v) id (2 * ε) (fun _ _ => evalWith_drawModulus_failure_le κ t v ε hκ)

private theorem evalWith_mapM_drawModulus_rows_failure_le (κ : SamplerRequest → PMF (Option ℕ))
    (t v rows cols : ℕ) (ε : ℝ≥0∞) (hκ : ∀ avoid, κ (.prime t v avoid) none ≤ ε) :
    (OracleComp.evalWith κ ((List.range rows).mapM fun _ =>
      (List.range cols).mapM fun _ => drawModulus t v)).toOuterMeasure
      {bs | bs.mapM (·.mapM id) = none} ≤ rows * (cols * (2 * ε)) := by
  simpa only [List.length_range] using evalWith_mapM_failure_le κ (List.range rows)
    (fun _ => (List.range cols).mapM fun _ => drawModulus t v) (fun bs => bs.mapM id)
    (cols * (2 * ε)) (fun _ _ => evalWith_mapM_drawModulus_failure_le κ t v cols ε hκ)

theorem keyGen_dummy_le (S : LevelledSetup) (lam L : ℕ)
    (hprime : ∀ a, (SamplerRequest.prime (S.prm lam).t (logLam lam) a).sampler.exhaustion ≤
      ENNReal.ofReal (Real.exp (-8 * (logLam lam : ℝ) ^ 2))) :
    Pr[ProbComp.eval (DrawComp.run (S.keyGen lam L)), {k | k.IsDummy}] ≤
      2 * (L + 1) * ((S.prm lam).Gamma + 1) * Real.exp (-8 * (logLam lam : ℝ) ^ 2) := by
  classical
  let κ : SamplerRequest → PMF (Option ℕ) := fun q => ProbComp.eval q.sampler.run
  let e : ℝ := Real.exp (-8 * (logLam lam : ℝ) ^ 2)
  let ε : ℝ≥0∞ := ENNReal.ofReal e
  let t := (S.prm lam).t
  let Γ := (S.prm lam).Gamma
  let bnd := (List.range (L + 1)).mapM fun _ => drawModulus t (logLam lam)
  rw [DrawComp.run, eval_cappedRun]
  change ((OracleComp.evalWith κ (S.keyGen lam L)).toOuterMeasure {k | k.IsDummy}).toReal ≤ _
  by_cases htest : S.Tests lam
  · have hbnd : (OracleComp.evalWith κ bnd).toOuterMeasure {bs | bs.mapM id = none} ≤
        (L + 1 : ℕ) * (2 * ε) :=
      evalWith_mapM_drawModulus_failure_le κ t (logLam lam) (L + 1) ε hprime
    have hinn := evalWith_mapM_drawModulus_rows_failure_le κ t (logLam lam) L Γ ε hprime
    have hkey : (OracleComp.evalWith κ (S.keyGen lam L)).toOuterMeasure {k | k.IsDummy} ≤
        (L + 1 : ℕ) * (2 * ε) + L * (Γ * (2 * ε)) := by
      rw [LevelledSetup.keyGen, ite_eq_left htest, OracleComp.evalWith_bind]
      refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add _ _
        {bs : List (Option (ℕ × ℕ)) | bs.mapM id = none} {k : Keys | k.IsDummy}
        (L * (Γ * (2 * ε))) ?_).trans (add_le_add hbnd le_rfl)
      intro bs _ hbs
      rw [OracleComp.evalWith_bind]
      refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add _ _
        {xs : List (List (Option (ℕ × ℕ))) | xs.mapM (·.mapM id) = none}
        {k : Keys | k.IsDummy} 0 ?_).trans ?_
      intro xs _ hxs
      cases hB : bs.mapM id with
      | none => exact (hbs hB).elim
      | some b =>
        cases hI : xs.mapM (·.mapM id) with
        | none => exact (hxs hI).elim
        | some i =>
          simp [OracleComp.evalWith_bind, PMF.toOuterMeasure_bind_apply, Keys.IsDummy]
      · rwa [add_zero]
    have hprod : (L + 1 : ℕ) * (2 * ε) + L * (Γ * (2 * ε)) ≤
        (2 : ℝ≥0∞) * (L + 1) * (Γ + 1) * ε := by
      push_cast
      calc
        _ ≤ ((L : ℝ≥0∞) + 1) * (2 * ε) + (L + 1) * (Γ * (2 * ε)) := by
          gcongr
          exact le_self_add
        _ = _ := by ring
    have hreal := ENNReal.toReal_mono (by
      dsimp [ε]
      finiteness) (hkey.trans hprod)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_add, ε, e, Γ, Real.exp_nonneg] using hreal
  · rw [LevelledSetup.keyGen, ite_eq_right htest, OracleComp.evalWith_pure]
    simp [PMF.toOuterMeasure_pure_apply, Keys.clear, Keys.IsDummy]
    positivity

end LevelledHE.Lib.Samplers

end
