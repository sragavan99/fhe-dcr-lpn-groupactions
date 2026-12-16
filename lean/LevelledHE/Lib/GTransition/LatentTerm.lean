module

public import LevelledHE.Lib.GTransition.PhaseCaps
public import LevelledHE.Lib.GTransition.Concentration
public import CslibFrontier.Probability.PMF.BindFailure
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.PMF.RealExpect

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G Cslib.Probability
open scoped ENNReal

/-- A trial draws a uniform true label even when the actor preparation fails.
The Boolean records that the actor was accepted and the estimate equals the label. -/
noncomputable def checkedLabel {order : ℕ} [NeZero order] (b : ℕ) (failure : Set.Icc (0 : ℝ) 1) :
    PMF (ZMod order × Bool) :=
  (PMF.uniformOfFintype (ZMod order)).bind fun label =>
    ((PMF.coin failure).bind fun failed =>
      if failed then PMF.pure false else (labelEstimateLaw b label).map (· == label)).map (label, ·)

theorem checkedLabel_map_label {order : ℕ} [NeZero order] (b : ℕ) (failure : Set.Icc (0 : ℝ) 1) :
    (checkedLabel (order := order) b failure).map Prod.fst = PMF.uniformOfFintype _ := by
  unfold checkedLabel
  rw [PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (PMF.uniformOfFintype (ZMod order))]
  congr 1
  funext label
  rw [PMF.map_comp]
  change (PMF.map (Function.const Bool label) _) = _
  exact PMF.map_const _ _

/-- The first bad trial is charged to actor exhaustion or an incorrect estimate. -/
theorem checkedLabel_bad_le {order : ℕ} [NeZero order] {b : ℕ} (horder : order < 2 ^ b)
    (failure : Set.Icc (0 : ℝ) 1) :
    ((checkedLabel (order := order) b failure).toOuterMeasure {z | z.2 = false}).toReal ≤
      (failure : ℝ) + trialLabelError b := by
  classical
  have hestimate (label : ZMod order) :
      (((labelEstimateLaw b label).map (· == label)).toOuterMeasure {false}).toReal ≤
        trialLabelError b := by
    rw [PMF.toOuterMeasure_map_apply]
    have he : (fun x : ZMod order => x == label) ⁻¹' ({false} : Set Bool) =
        ({label} : Set (ZMod order))ᶜ := by ext x; simp
    rw [he, PMF.toOuterMeasure_toReal_compl, PMF.toOuterMeasure_apply_singleton]
    linarith only [labelEstimateLaw_success horder label]
  have hstep (label : ZMod order) :
      (((PMF.coin failure).bind fun failed => if failed then PMF.pure false
          else (labelEstimateLaw b label).map (· == label)).toOuterMeasure {false}).toReal ≤
        (failure : ℝ) + trialLabelError b := by
    rw [PMF.toOuterMeasure_bind_toReal, Fintype.sum_bool]
    simp only [Bool.false_eq_true, PMF.coin_apply_toReal,
      PMF.toOuterMeasure_apply_singleton, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one]
    have h := mul_le_mul_of_nonneg_left (hestimate label) (sub_nonneg.mpr failure.property.2)
    rw [PMF.toOuterMeasure_apply_singleton] at h
    have ht : 0 ≤ trialLabelError b := by unfold trialLabelError; positivity
    have hp := mul_nonneg failure.property.1 ht
    nlinarith only [h, hp]
  unfold checkedLabel
  rw [PMF.toOuterMeasure_bind_toReal]
  calc
    _ ≤ ∑ label : ZMod order, ((PMF.uniformOfFintype (ZMod order)) label).toReal *
        ((failure : ℝ) + trialLabelError b) := by
      apply Finset.sum_le_sum
      intro label _
      rw [PMF.toOuterMeasure_map_apply]
      exact mul_le_mul_of_nonneg_left (hstep label) ENNReal.toReal_nonneg
    _ = _ := by
      rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

/-- Run the term on correct estimates and stop on the first bad trial.
A successful result is the running sum at the first passing, positive-sign fusion. -/
noncomputable def runCheckedTerm {order : ℕ} (draw : PMF (ZMod order × Bool)) (J : ℕ) (q : ℚ) :
    ℕ → ZMod order → PMF (Option (ZMod order))
  | 0, _ => PMF.pure none
  | n + 1, running =>
      draw.bind fun (label, good) =>
        if good then
          if phaseFilter J (running + label) q then
            (PMF.uniformOfFintype Bool).bind fun sign =>
              if sign then runCheckedTerm draw J q n (running - label)
              else PMF.pure (some (running + label))
          else runCheckedTerm draw J q n running
        else PMF.pure none

theorem runCheckedTerm_support_filter {order : ℕ} (draw : PMF (ZMod order × Bool)) (J : ℕ) (q : ℚ)
    (n : ℕ) (running result : ZMod order)
    (hr : some result ∈ (runCheckedTerm draw J q n running).support) :
    phaseFilter J result q = true := by
  induction n generalizing running with
  | zero => simp [runCheckedTerm] at hr
  | succ n ih =>
    rw [runCheckedTerm, PMF.mem_support_bind_iff] at hr
    obtain ⟨⟨label, good⟩, _, h⟩ := hr
    by_cases hgood : good = true
    · simp only [hgood, ite_true] at h
      by_cases hf : phaseFilter J (running + label) q = true
      · simp only [hf, ite_true, PMF.mem_support_bind_iff] at h
        obtain ⟨sign, _, hz⟩ := h
        cases sign
        · simp only [Bool.false_eq_true, ite_false, PMF.mem_support_pure_iff, Option.some.injEq] at hz
          rwa [hz]
        · exact ih _ hz
      · simp only [hf] at h
        exact ih _ h
    · simp [hgood] at h

private theorem runCheckedTerm_error_aux {order : ℕ} [NeZero order]
    (draw : PMF (ZMod order × Bool)) (hlabel : draw.map Prod.fst = PMF.uniformOfFintype _)
    (J : ℕ) (q : ℚ) (n : ℕ) (running : ZMod order) :
    (runCheckedTerm draw J q n running) none ≤
      (runTermCap (idealTermStep J q) n running) true +
        (n : ℝ≥0∞) * draw.toOuterMeasure {z | z.2 = false} := by
  induction n generalizing running with
  | zero => simp [runCheckedTerm, runTermCap]
  | succ n ih =>
    let δ := draw.toOuterMeasure {z | z.2 = false}
    simp only [← PMF.toOuterMeasure_apply_singleton] at ih ⊢
    rw [runCheckedTerm, runTermCap, idealTermStep, ← hlabel, PMF.bind_map, PMF.bind_bind]
    simp only [Function.comp_apply]
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    apply PMF.toOuterMeasure_bind_le_add_of_le _ _ _ _ _ _ ((n : ℝ≥0∞) * δ)
    rintro ⟨label, good⟩ _ hg
    have hgood : good = true := by cases good <;> simp_all
    simp only [hgood, ite_true]
    by_cases hf : phaseFilter J (running + label) q = true
    · simp only [hf, ite_true, PMF.bind_map, PMF.toOuterMeasure_apply_singleton]
      rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
      simp only [Function.comp_apply, Bool.false_eq_true, ite_false, ite_true, PMF.pure_apply,
        (show (none : Option (ZMod order)) ≠ some (running + label) from by simp), Bool.true_eq_false, mul_zero, add_zero]
      have hc : PMF.uniformOfFintype Bool true ≤ 1 := PMF.coe_le_one _ _
      have hh := ih (running - label)
      simp only [PMF.toOuterMeasure_apply_singleton] at hh
      refine (mul_le_mul_of_nonneg_left hh zero_le).trans ?_
      rw [mul_add]
      exact add_le_add_right (mul_le_of_le_one_left' hc) _
    · simpa [hf, δ] using ih running

/-- The adaptive term charges at most one bad-label probability per attempted draw, in
addition to the exhaustion probability of the coupled process with all labels correct. -/
theorem runCheckedTerm_error {order : ℕ} [NeZero order]
    (draw : PMF (ZMod order × Bool)) (hlabel : draw.map Prod.fst = PMF.uniformOfFintype _)
    (J v : ℕ) (hJ : 1 ≤ J) (horder : 2 ≤ order) (q : ℚ) (running : ZMod order) :
    ((runCheckedTerm draw J q (phaseTermCap J v) running) none).toReal ≤
      (phaseTermCap J v : ℝ) * (draw.toOuterMeasure {z | z.2 = false}).toReal +
        Real.exp (-64 * ((v : ℝ) ^ 2 + 1)) := by
  have h := runCheckedTerm_error_aux draw hlabel J q (phaseTermCap J v) running
  have hδ := PMF.toOuterMeasure_ne_top draw {z | z.2 = false}
  have hprod : ((phaseTermCap J v : ℕ) : ℝ≥0∞) * draw.toOuterMeasure {z | z.2 = false} ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hδ
  have h' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hprod⟩) h
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hprod, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    add_comm] at h'
  exact h'.trans (add_le_add_right (idealTerm_exhaustion hJ horder q running v) _)

end LevelledHE.Lib.GTransition

end
