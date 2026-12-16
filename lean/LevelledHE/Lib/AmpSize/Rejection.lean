module

public import LevelledHE.Lib.AmpSize.Sampling
public import CslibFrontier.Languages.Probabilistic.Retry
public import CslibFrontier.Probability.PMF.Filter
public import CslibFrontier.Probability.PMF.NonsingularMatrix
public import CslibFrontier.Probability.Product.Split
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Rejection sampling for a matrix of full row rank. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Probability
open scoped ENNReal

private theorem closeTo_eval_retry {α : Type} (good : α → Prop) [DecidablePred good]
    {p q : ProbComp α} {ε : ℝ≥0∞} (h : CloseTo p.eval q.eval ε) (fuel : ℕ) :
    CloseTo (ProbComp.eval (OracleComp.retry good p fuel)) (ProbComp.eval (OracleComp.retry good q fuel)) (fuel * ε) := by
  induction fuel with
  | zero => simpa only [Nat.cast_zero, zero_mul, OracleComp.retry_zero] using CloseTo.refl _
  | succ fuel ih =>
    rw [OracleComp.retry_succ, OracleComp.retry_succ, ProbComp.eval_bind, ProbComp.eval_bind,
      Nat.cast_succ, add_mul, one_mul, add_comm]
    refine h.bind fun a _ => ?_
    by_cases ha : good a
    · simp only [ha, ite_true]
      exact (CloseTo.refl _).mono zero_le
    · simpa only [ha, ite_false] using ih

/-- Mark rejected proposals by a failure output. -/
def markRejected {α : Type} (good : α → Bool) (a : α) : Option α :=
  if good a then some a else none

/-- At most the given number of proposals are made, with the first accepted proposal returned.
On exhaustion, return the supplied fallback. -/
noncomputable def cappedRejection {α : Type} (proposal : ProbComp α)
    (good : α → Bool) (fallback : α) (fuel : ℕ) : ProbComp α :=
  (fun o => o.getD fallback) <$> OracleComp.retrySome (markRejected good <$> proposal) fuel

theorem closeTo_cappedRejection_filter {α : Type} {proposal reference : ProbComp α} {ε q : ℝ≥0∞}
    (good : α → Bool) (fallback : α) (fuel : ℕ) (h : CloseTo proposal.eval reference.eval ε)
    (hsome : ∃ a ∈ {a | good a = true}, a ∈ reference.eval.support)
    (hfail : reference.eval.toOuterMeasure {a | good a = false} ≤ q) :
    CloseTo (cappedRejection proposal good fallback fuel).eval
      (reference.eval.filter {a | good a = true} hsome) (fuel * ε + q ^ fuel) := by
  let exactAttempt := markRejected good <$> reference
  let cappedAttempt := markRejected good <$> proposal
  let success : Set (Option α) := {o | o.isSome = true}
  have hattempt : CloseTo cappedAttempt.eval exactAttempt.eval ε := by
    simpa only [cappedAttempt, exactAttempt, ProbComp.eval_map] using h.map (markRejected good)
  have hretry : CloseTo (OracleComp.retrySome cappedAttempt fuel).eval
      (OracleComp.retrySome exactAttempt fuel).eval (fuel * ε) := by
    simpa only [OracleComp.retrySome, ProbComp.eval_map] using
      (closeTo_eval_retry (fun o : Option α => o.isSome = true) hattempt fuel).map Option.join
  have hpre : markRejected good ⁻¹' success = {a | good a = true} := by
    ext a
    cases ha : good a <;> simp [markRejected, success, ha]
  have hsuccess : ∃ o ∈ success, o ∈ exactAttempt.eval.support := by
    obtain ⟨a, ha, hmem⟩ := hsome
    refine ⟨markRejected good a, ?_, ?_⟩
    · rw [← hpre] at ha
      exact ha
    · dsimp only [exactAttempt]
      rw [ProbComp.eval_map, PMF.mem_support_map_iff]
      exact ⟨a, hmem, rfl⟩
  have hnone : exactAttempt.eval none ≤ q := by
    dsimp only [exactAttempt]
    rw [ProbComp.eval_map, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    have hpre' : markRejected good ⁻¹' {none} = {a | good a = false} := by
      ext a
      cases ha : good a <;> simp [markRejected, ha]
    rwa [hpre']
  have hcond : (OracleComp.conditionedSome exactAttempt hsuccess).map (fun o => o.getD fallback) =
      reference.eval.filter {a | good a = true} hsome := by
    have hset : ∃ a ∈ markRejected good ⁻¹' success, a ∈ reference.eval.support := hpre ▸ hsome
    simp only [OracleComp.conditionedSome, exactAttempt, ProbComp.eval_map]
    have hsuccess' : ∃ o ∈ success, o ∈ (reference.eval.map (markRejected good)).support := by
      simpa only [exactAttempt, ProbComp.eval_map] using hsuccess
    rw [PMF.filter_map reference.eval (markRejected good) success hsuccess' hset, PMF.map_comp]
    have hfilt : reference.eval.filter (markRejected good ⁻¹' success) hset =
        reference.eval.filter {a | good a = true} hsome := by
      ext a
      simp only [PMF.filter_apply, hpre]
    rw [hfilt]
    refine (PMF.map_congr_on_support _ _ id fun a ha => ?_).trans (PMF.map_id _)
    have ha' := ((PMF.mem_support_filter_iff _).mp ha).1
    simp only [Set.mem_ofPred_eq] at ha'
    simp only [Function.comp_apply, markRejected, ha', ite_true, Option.getD_some, id_eq]
  have hend := (hretry.trans (OracleComp.closeTo_retrySome_conditioned exactAttempt hsuccess fuel hnone)).map
    (fun o => o.getD fallback)
  rw [hcond] at hend
  simpa only [cappedRejection, ProbComp.eval_map, cappedAttempt] using hend

/-- A uniform matrix proposal using independent capped field draws for its entries. -/
noncomputable def cappedMatrix (r a b attempts : ℕ) : ProbComp (Matrix (Fin a) (Fin b) (ZMod r)) :=
  Matrix.of <$> (OracleComp.pi fun _ : Fin a => OracleComp.pi fun _ : Fin b =>
    cappedField r attempts)

theorem closeTo_cappedMatrix_uniform (r a b attempts : ℕ) [NeZero r] :
    CloseTo (cappedMatrix r a b attempts).eval
      (PMF.uniformOfFintype (Matrix (Fin a) (Fin b) (ZMod r)))
      (a * b * ENNReal.ofReal ((1 / 2 : ℝ) ^ attempts)) := by
  have hrow := CloseTo.piFin (k := b) (fun _ => closeTo_cappedField_uniform r attempts)
  have hmat := CloseTo.piFin (k := a) (fun _ => hrow)
  simpa only [cappedMatrix, ProbComp.eval_map, ProbComp.eval_pi_eq_piFin, PMF.piFin_eq_pi,
    PMF.pi_uniformOfFintype, PMF.uniformOfFintype_map_equiv, mul_assoc] using hmat.map Matrix.of

private def firstRows {F : Type} {a b : ℕ} (hab : a ≤ b) (M : Matrix (Fin b) (Fin b) F) :
    Matrix (Fin a) (Fin b) F :=
  Matrix.of fun i => M (Fin.castLE hab i)

private theorem rank_firstRows_of_isUnit {F : Type} [Field F] {a b : ℕ} (hab : a ≤ b)
    (M : Matrix (Fin b) (Fin b) F) (hM : IsUnit M.det) : (firstRows hab M).rank = a := by
  have hrow := Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr hM)
  have hrows : LinearIndependent F (firstRows hab M).row :=
    hrow.comp (Fin.castLE hab) (Fin.castLEEmb hab).injective
  rw [← Matrix.finrank_span_range_row, finrank_span_eq_card hrows, Fintype.card_fin]

theorem prob_rank_lt_le_half (r a b : ℕ) [Fact r.Prime] (hr : 3 ≤ r) (hab : a ≤ b) :
    (PMF.uniformOfFintype (Matrix (Fin a) (Fin b) (ZMod r))).toOuterMeasure
      {A | A.rank ≠ a} ≤ ENNReal.ofReal (1 / 2) := by
  have hmap : (PMF.uniformOfFintype (Matrix (Fin b) (Fin b) (ZMod r))).map (firstRows hab) =
      PMF.uniformOfFintype (Matrix (Fin a) (Fin b) (ZMod r)) := by
    change (PMF.uniformOfFintype (Fin b → Fin b → ZMod r)).map
      (fun M i => M (Fin.castLE hab i)) = PMF.uniformOfFintype (Fin a → Fin b → ZMod r)
    rw [← PMF.pi_uniformOfFintype, PMF.pi_map_comp_injective _ (e := Fin.castLE hab) (Fin.castLEEmb hab).injective,
      PMF.pi_uniformOfFintype]
  have hsub : firstRows hab ⁻¹' {A : Matrix (Fin a) (Fin b) (ZMod r) | A.rank ≠ a} ⊆
      {M | ¬ IsUnit M.det} :=
    fun M hRank hUnit => hRank (rank_firstRows_of_isUnit hab M hUnit)
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono hsub).trans ((PMF.toOuterMeasure_singularMatrices_le (ZMod r) b).trans ?_)
  rw [ZMod.card]
  have hcard : (2 : ENNReal) ≤ (r - 1 : ℕ) := by exact_mod_cast (show 2 ≤ r - 1 by omega)
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_le_inv.mpr hcard

/-- Try a bounded number of independently sampled matrices and return the first of full row rank.
The fallback is the rectangular identity. -/
noncomputable def cappedRankMatrix (r a b attempts fuel : ℕ) :
    ProbComp (Matrix (Fin a) (Fin b) (ZMod r)) := by
  classical
  exact cappedRejection (cappedMatrix r a b attempts) (fun M => decide (M.rank = a))
    (Matrix.of fun i j => if i.val = j.val then 1 else 0) fuel

theorem closeTo_cappedRankMatrix_uniform (r a b attempts fuel : ℕ)
    [Fact r.Prime] (hr : 3 ≤ r) (hab : a ≤ b) :
    CloseTo (cappedRankMatrix r a b attempts fuel).eval (uniformRankMatrix r a b a)
      (fuel * (a * b * ENNReal.ofReal ((1 / 2 : ℝ) ^ attempts)) +
        ENNReal.ofReal (1 / 2) ^ fuel) := by
  classical
  let reference := ProbComp.uniform (Matrix (Fin a) (Fin b) (ZMod r))
  let good := fun M : Matrix (Fin a) (Fin b) (ZMod r) => decide (M.rank = a)
  have hsome : ∃ M ∈ {M | good M = true}, M ∈ reference.eval.support := by
    refine ⟨firstRows hab 1, ?_, ?_⟩
    · simp only [good, Set.mem_ofPred_eq, decide_eq_true_eq]
      exact rank_firstRows_of_isUnit hab _ (by rw [Matrix.det_one]; exact isUnit_one)
    · simp only [reference, ProbComp.eval_uniform, PMF.mem_support_uniformOfFintype]
  let fallback : Matrix (Fin a) (Fin b) (ZMod r) :=
    Matrix.of fun i j => if i.val = j.val then 1 else 0
  have h := closeTo_cappedRejection_filter good fallback fuel
    (proposal := cappedMatrix r a b attempts) (reference := reference)
    (ε := (a : ENNReal) * b * ENNReal.ofReal ((1 / 2 : ℝ) ^ attempts)) (q := ENNReal.ofReal (1 / 2))
    (by simpa only [reference, ProbComp.eval_uniform] using closeTo_cappedMatrix_uniform r a b attempts)
    hsome (by simpa only [reference, good, ProbComp.eval_uniform, decide_eq_false_iff_not]
      using prob_rank_lt_le_half r a b hr hab)
  have hfilter : reference.eval.filter {M | good M = true} hsome = uniformRankMatrix r a b a := by
    have hf := Sanity.Prefix.uniformRankMatrix_eq_filter r a b a
      (by simpa only [good, reference, ProbComp.eval_uniform, decide_eq_true_eq] using hsome)
    rw [hf]
    have hpred : {M | good M = true} = {M | M.rank = a} := by
      ext M
      simp only [Set.mem_ofPred_eq, good, decide_eq_true_eq]
    ext M
    simp only [PMF.filter_apply, reference, ProbComp.eval_uniform, hpred]
  rw [hfilter] at h
  exact h

private theorem matrix_rejection_factor_le (n : ℕ) (hn : 16 ≤ n) :
    4 * n * (3 * n + 1) ^ 2 + 1 ≤ 2 ^ (3 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn₀ : 4 * (n + 1) ≤ 2 * (4 * n) := by omega
    have hn₁ : 3 * (n + 1) + 1 ≤ 2 * (3 * n + 1) := by omega
    calc
      4 * (n + 1) * (3 * (n + 1) + 1) ^ 2 + 1
          ≤ (2 * (4 * n)) * (2 * (3 * n + 1)) ^ 2 + 1 := by gcongr
      _ ≤ 8 * (4 * n * (3 * n + 1) ^ 2 + 1) := by
        rw [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide]
        calc
          _ = 8 * (4 * n * (3 * n + 1) ^ 2) + 1 := by ring
          _ ≤ _ := by omega
      _ ≤ 8 * 2 ^ (3 * n) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (3 * (n + 1)) := by
        rw [show 3 * (n + 1) = 3 * n + 3 by omega, pow_add, mul_comm]
        norm_num

theorem closeTo_cappedRankMatrix (r n a b : ℕ) [Fact r.Prime] (hr : 3 ≤ r)
    (hn : 16 ≤ n) (hab : a ≤ b) (hb : b ≤ 3 * n + 1) :
    CloseTo (cappedRankMatrix r a b (4 * n) (4 * n)).eval (uniformRankMatrix r a b a)
      (ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹) := by
  refine (closeTo_cappedRankMatrix_uniform r a b (4 * n) (4 * n) hr hab).mono ?_
  have hfactor : 4 * n * a * b + 1 ≤ 2 ^ (3 * n) := calc
    _ ≤ 4 * n * (3 * n + 1) ^ 2 + 1 := by
      rw [pow_two, ← mul_assoc]
      gcongr
      exact hab.trans hb
    _ ≤ _ := matrix_rejection_factor_le n hn
  have hfactor' :
      (4 * (n : ℝ)) * (a : ℝ) * (b : ℝ) + 1 ≤ (2 : ℝ) ^ (3 * n) := by exact_mod_cast hfactor
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (4 * n) := by positivity
  have hbnd :
      (4 * (n : ℝ)) * (a : ℝ) * (b : ℝ) * (1 / 2 : ℝ) ^ (4 * n) +
        (1 / 2 : ℝ) ^ (4 * n) ≤ ((2 : ℝ) ^ n)⁻¹ := calc
    _ = ((4 * (n : ℝ)) * (a : ℝ) * (b : ℝ) + 1) * (1 / 2 : ℝ) ^ (4 * n) := by ring
    _ ≤ (2 : ℝ) ^ (3 * n) * (1 / 2 : ℝ) ^ (4 * n) :=
      mul_le_mul_of_nonneg_right hfactor' hp
    _ = _ := by
      rw [one_div, inv_pow, show 4 * n = 3 * n + n by omega, pow_add]
      field_simp
  have hle := ENNReal.ofReal_le_ofReal hbnd
  rw [ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤
      (4 * (n : ℝ)) * (a : ℝ) * (b : ℝ) * (1 / 2 : ℝ) ^ (4 * n)) hp,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) * (a : ℝ) * (b : ℝ)),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) * (a : ℝ)),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ)),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
  simpa only [Nat.cast_mul, Nat.cast_ofNat, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc] using hle

end LevelledHE.Lib.AmpSize

end
