/-
The maximal coupling construction below is adapted from cslib-frontier's
Probability/StatisticalDistance/Coupling.lean.
Copyright (c) 2026 Samuel Schlesinger, Renfei Zhou. All rights reserved.
Released under the Apache License, Version 2.0.
-/

module

public import LevelledHE.Sanity.Samplers
public import CslibFrontier.Probability.PMF.EventCalculus
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! General estimates for bounded rejection sampling and adaptive sequences of draws. -/

@[expose] public section

namespace LevelledHE.Lib.Samplers

open Cslib Cslib.Probability
open LevelledHE.Sanity.Samplers
open scoped ENNReal

theorem eval_attemptOption_none {β : Type} (s : CappedSampler β) :
    ProbComp.eval s.attemptOption none =
      (ProbComp.eval s.attempt).toOuterMeasure {a | ¬ s.good a} := by
  unfold CappedSampler.attemptOption
  rw [ProbComp.eval_map, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext b
  let _ := s.decGood
  by_cases hb : s.good b <;> simp [hb]

theorem exhaustion_eq {β : Type} (s : CappedSampler β) :
    s.exhaustion = (1 - s.successProb) ^ s.cap := by
  unfold CappedSampler.exhaustion CappedSampler.run CappedSampler.successProb
  rw [ProbComp.eval_eq_evalWith, OracleComp.evalWith_retry_none]
  have h := PMF.toOuterMeasure_compl (ProbComp.eval s.attempt) {a | s.good a}
  rw [← ProbComp.eval_eq_evalWith]
  exact congrArg (· ^ s.cap) h

theorem eval_run_eq_retrySome {β : Type} (s : CappedSampler β) :
    ProbComp.eval s.run = ProbComp.eval (OracleComp.retrySome s.attemptOption s.cap) := by
  ext o
  cases o with
  | none =>
    unfold CappedSampler.run
    rw [OracleComp.eval_retrySome_none, eval_attemptOption_none, ProbComp.eval_eq_evalWith,
      OracleComp.evalWith_retry_none]
    rfl
  | some b =>
    unfold CappedSampler.run
    rw [OracleComp.eval_retrySome_some, eval_attemptOption_some, eval_attemptOption_none,
      ProbComp.eval_eq_evalWith, OracleComp.evalWith_retry_some]
    rfl

theorem eval_run_some {β : Type} (s : CappedSampler β) (h : s.successProb ≠ 0) (b : β) :
    ProbComp.eval s.run (some b) = (1 - s.exhaustion) * s.exact (some b) := by
  have hgood : ∃ o ∈ ({o : Option β | o.isSome = true} : Set (Option β)),
      o ∈ (ProbComp.eval s.attemptOption).support := by
    rw [← mass_attemptOption] at h
    rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff] at h
    obtain ⟨o, hsupp, ho⟩ := h
    exact ⟨o, ho, hsupp⟩
  have hnone : s.exhaustion = ProbComp.eval s.attemptOption none ^ s.cap := by
    unfold CappedSampler.exhaustion
    rw [eval_run_eq_retrySome, OracleComp.eval_retrySome_none]
  rw [eval_run_eq_retrySome, OracleComp.eval_retrySome_some_eq_conditioned _ hgood,
    hnone, CappedSampler.exact, OracleComp.totalConditionedSome_of_exists _ hgood]

theorem closeTo_run_exact {β : Type} (s : CappedSampler β) :
    CloseTo (ProbComp.eval s.run) s.exact s.exhaustion := by
  unfold CappedSampler.exhaustion CappedSampler.exact
  rw [eval_run_eq_retrySome, OracleComp.eval_retrySome_none]
  exact OracleComp.closeTo_retrySome_totalConditionedSome _ _ le_rfl

theorem successProb_of_uniform {β : Type} [DecidableEq β] (s : CappedSampler β)
    (A G : Finset β) (w : ℝ≥0∞) (hw : w ≠ 0)
    (hatt : ∀ x, ProbComp.eval s.attempt x = if x ∈ A then w else 0)
    (hG : ∀ x, x ∈ G ↔ x ∈ A ∧ s.good x) :
    s.successProb = G.card * w := by
  unfold CappedSampler.successProb
  rw [PMF.toOuterMeasure_apply_eq_of_inter_support_eq (t := G), PMF.toOuterMeasure_apply_finset,
    Finset.sum_congr rfl fun x hx => by rw [hatt, ite_eq_left ((hG x).1 hx).1],
    Finset.sum_const, nsmul_eq_mul]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, PMF.mem_support_iff, hatt, Finset.mem_coe, hG]
  by_cases hx : x ∈ A
  · simp [hx, hw]
  · simp [hx]

theorem exhaustion_le_exp {β : Type} (s : CappedSampler β) (p : ℝ) (hp : 0 ≤ p)
    (hs : ENNReal.ofReal p ≤ s.successProb) :
    s.exhaustion ≤ ENNReal.ofReal (Real.exp (-(s.cap : ℝ) * p)) := by
  rw [exhaustion_eq]
  have hone : (1 : ℝ≥0∞) - ENNReal.ofReal p = ENNReal.ofReal (1 - p) := by
    rw [ENNReal.ofReal_sub 1 hp, ENNReal.ofReal_one]
  calc
    _ ≤ (1 - ENNReal.ofReal p) ^ s.cap :=
      pow_le_pow_left' (tsub_le_tsub_left hs 1) s.cap
    _ ≤ (ENNReal.ofReal (Real.exp (-p))) ^ s.cap := by
      rw [hone]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by
        simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p))) s.cap
    _ = _ := by
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul]
      congr 2
      ring

theorem eval_cappedRun {ι β α : Type} (sampler : ι → CappedSampler β)
    (P : OracleComp (fun _ : ι => Option β) α) :
    ProbComp.eval (cappedRun sampler P) =
      OracleComp.evalWith (fun q => ProbComp.eval (sampler q).run) P := by
  rw [cappedRun, ProbComp.eval_interpret, OracleComp.evalWith_eq_interpret]

theorem closeTo_cappedRun_exactRun {ι β α : Type} {sampler : ι → CappedSampler β}
    {P : OracleComp (fun _ : ι => Option β) α} {m : ℕ} {ε : ℝ≥0∞}
    (h : DrawsAtMost sampler ε P m) :
    CloseTo (ProbComp.eval (cappedRun sampler P)) (exactRun sampler P) (m * ε) := by
  induction h with
  | pure a m =>
    rw [eval_cappedRun, exactRun, OracleComp.evalWith_pure, OracleComp.evalWith_pure]
    exact (CloseTo.refl _).mono zero_le
  | queryBind q cont m hq _ ih =>
    simp only [eval_cappedRun, exactRun, OracleComp.evalWith_bind, OracleComp.evalWith_query] at ih ⊢
    have h₁ := CloseTo.bind_right (ProbComp.eval (sampler q).run) ih
    have h₂ := ((closeTo_run_exact (sampler q)).mono hq).bind_left
      (fun o => OracleComp.evalWith (fun q => (sampler q).exact) (cont o))
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using h₁.trans h₂

/-- Two probability mass functions on an arbitrary type admit a coupling whose disagreement
probability is exactly their positive-part mass `∑' a, (μ a - ν a)`. The coupling puts
`min (μ a) (ν a)` on the diagonal and independently pairs the two residual masses. -/
private theorem exists_coupling_toOuterMeasure_eq_tsum_tsub {α : Type} (μ ν : PMF α) :
    ∃ ω : PMF (α × α), ω.map Prod.fst = μ ∧ ω.map Prod.snd = ν ∧
      ω.toOuterMeasure {p | p.1 ≠ p.2} = ∑' a, (μ a - ν a) := by
  classical
  let e : α → ℝ≥0∞ := fun a => μ a - ν a
  let f : α → ℝ≥0∞ := fun a => ν a - μ a
  let m : α → ℝ≥0∞ := fun a => min (μ a) (ν a)
  let δ : ℝ≥0∞ := ∑' a, e a
  have hμsplit (a : α) : μ a = e a + m a := tsub_add_min.symm
  have hνsplit (a : α) : ν a = f a + m a := by
    simp only [f, m, min_comm (μ a)]
    exact tsub_add_min.symm
  have hδf : ∑' a, f a = δ := Probability.PMF.tsum_tsub_comm ν μ
  have hδ_ne_top : δ ≠ ⊤ :=
    ne_top_of_le_ne_top μ.tsum_coe_ne_top (tsum_le_tsum fun _ => tsub_le_self)
  have hcancel (x : ℝ≥0∞) (hx : δ = 0 → x = 0) : x * δ * δ⁻¹ = x := by
    by_cases hδ : δ = 0
    · simp [hx hδ]
    · rw [mul_assoc, ENNReal.mul_inv_cancel hδ hδ_ne_top, mul_one]
  have he_zero (h : δ = 0) (a : α) : e a = 0 := (tsum_eq_zero_iff.mp h) a
  have hf_zero (h : δ = 0) (a : α) : f a = 0 := (tsum_eq_zero_iff.mp (hδf.trans h)) a
  have hef (a : α) : e a * f a = 0 := by
    rcases le_total (μ a) (ν a) with h | h <;> simp [e, f, tsub_eq_zero_of_le h]
  let w : α × α → ℝ≥0∞ := fun p =>
    (if p.1 = p.2 then m p.1 else 0) + e p.1 * f p.2 * δ⁻¹
  have hrow (a : α) : ∑' b, w (a, b) = μ a := by
    simp only [w, tsum_add, tsum_ite_eq', ENNReal.tsum_mul_right,
      ENNReal.tsum_mul_left, hδf]
    rw [hcancel _ fun h => he_zero h a, add_comm, ← hμsplit]
  have hcol (b : α) : ∑' a, w (a, b) = ν b := by
    simp only [w, tsum_add, tsum_ite_eq, ENNReal.tsum_mul_right]
    change m b + (δ * f b) * δ⁻¹ = ν b
    rw [mul_comm δ, hcancel _ fun h => hf_zero h b, add_comm, ← hνsplit]
  have htotal : ∑' p, w p = 1 := by rw [tsum_prod', tsum_congr hrow, μ.tsum_coe]
  let ω : PMF (α × α) := ⟨w, CompleteLattice.summable.hasSum_iff.mpr htotal⟩
  refine ⟨ω, ?_, ?_, ?_⟩
  · ext a
    rw [PMF.map_apply, tsum_prod', tsum_comm]
    simp only [ω, tsum_ite_eq']
    exact hrow a
  · ext b
    rw [PMF.map_apply, tsum_prod']
    simp only [ω, tsum_ite_eq']
    exact hcol b
  · have hind (p : α × α) :
        Set.indicator {p : α × α | p.1 ≠ p.2} ω p = e p.1 * f p.2 * δ⁻¹ := by
      by_cases hp : p.1 = p.2
      · rw [Set.indicator_of_notMem (by simpa using hp), hp, hef, zero_mul]
      · rw [Set.indicator_of_mem hp]
        change w p = _
        simp only [w, hp, ite_false, zero_add]
    rw [PMF.toOuterMeasure_apply, tsum_congr hind, tsum_prod']
    simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hδf]
    exact hcancel δ id

theorem couple_cappedRun_exactRun {ι β α : Type} {sampler : ι → CappedSampler β}
    {P : OracleComp (fun _ : ι => Option β) α} {m : ℕ} {ε : ℝ≥0∞}
    (h : DrawsAtMost sampler ε P m) :
    (∃ μ : PMF (α × α), μ.map Prod.fst = ProbComp.eval (cappedRun sampler P) ∧
      μ.map Prod.snd = exactRun sampler P ∧ μ.toOuterMeasure {x | x.1 ≠ x.2} ≤ m * ε) ∧
    CloseTo (ProbComp.eval (cappedRun sampler P)) (exactRun sampler P) (m * ε) := by
  have hclose := closeTo_cappedRun_exactRun h
  obtain ⟨μ, hfst, hsnd, hμ⟩ :=
    exists_coupling_toOuterMeasure_eq_tsum_tsub (ProbComp.eval (cappedRun sampler P))
      (exactRun sampler P)
  exact ⟨⟨μ, hfst, hsnd, hμ.trans_le (closeTo_iff_tsum_tsub_le.mp hclose)⟩, hclose⟩

end LevelledHE.Lib.Samplers

end
