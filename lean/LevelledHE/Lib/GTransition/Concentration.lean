module

public import LevelledHE.Lib.GTransition.Estimate
public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.PMF.EventCalculus

@[expose] public section

namespace LevelledHE.Lib.GTransition

open LevelledHE.G Cslib Cslib.Probability
open scoped ENNReal BigOperators

/-- The ideal signed score of a translation test, selected by its type. -/
noncomputable def testMean (φ : ℝ) (sine : Bool) : ℝ :=
  if sine then Real.sin (2 * Real.pi * φ) else Real.cos (2 * Real.pi * φ)

/-- The false outcome of a cosine or sine test has probability `(1 + mean) / 2`. -/
theorem labelTestLaw_false (φ : ℝ) (sine : Bool) :
    (labelTestLaw φ sine false).toReal = (1 + testMean φ sine) / 2 := by
  have hMean : -1 ≤ testMean φ sine := by
    cases sine
    · exact Real.neg_one_le_cos _
    · exact Real.neg_one_le_sin _
  rw [labelTestLaw, PMF.ofFintype_apply]
  change (ENNReal.ofReal ((1 + testMean φ sine) / 2)).toReal = _
  rw [ENNReal.toReal_ofReal]
  linarith only [hMean]

private theorem score_formula (b : Bool) : (hadamardScore b : ℝ) = 2 * (if b = false then 1 else 0) - 1 := by
  cases b <;> norm_num [hadamardScore]

private noncomputable def scoreMean {m : ℕ} (outcomes : Fin m → Bool) : ℚ :=
  ((∑ j : Fin m, hadamardScore (outcomes j) : ℤ) : ℚ) / m

private theorem scoreMean_sub_eq {m : ℕ} (hm : 0 < m) (outcomes : Fin m → Bool) (φ : ℝ) (sine : Bool) :
    (scoreMean outcomes : ℝ) - testMean φ sine =
      2 * ((∑ j : Fin m, if outcomes j = false then (1 : ℝ) else 0) / (m : ℝ) -
        (labelTestLaw φ sine false).toReal) := by
  rw [scoreMean, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, Int.cast_sum]
  simp_rw [score_formula]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, labelTestLaw_false]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

/-- Hoeffding and a union bound on the independent tests of each type at each doubling. -/
theorem labelEstimateLaw_success {b order : ℕ} [NeZero order] (horder : order < 2 ^ b)
    (label : ZMod order) : 1 - trialLabelError b ≤ (labelEstimateLaw b label label).toReal := by
  classical
  let κ := trialRepetitions b
  have hκ : 0 < κ := by unfold κ trialRepetitions; positivity
  let Key := Fin (b + 1) × Bool
  let tests (key : Key) := labelTestLaw (labelTurns label key.1.val) key.2
  let outcomesLaw : PMF (Key → Fin κ → Bool) := PMF.pi fun key => PMF.iid (tests key) κ
  let estimate (outcomes : Key → Fin κ → Bool) : ZMod order :=
    estimateLabel b order fun i => (scoreMean (outcomes (i, false)), scoreMean (outcomes (i, true)))
  let bad : Set (Key → Fin κ → Bool) :=
    {ω | ∃ i : Key, 1 / 64 ≤ |(∑ j : Fin κ, if ω i j = false then (1 : ℝ) else 0) / (κ : ℝ) -
      (tests i false).toReal|}
  have hprob : (outcomesLaw.toOuterMeasure bad).toReal ≤ trialLabelError b := by
    have h := PMF.pi_iid_freq_hoeffding_union hκ tests (fun _ => false) (γ := 1 / 64) (by norm_num)
    have hcard : Fintype.card Key = (b + 1) * 2 := by simp [Key]
    have hc : (κ : ℝ) = (2 : ℝ) ^ 18 * ((b : ℝ) + 1) ^ 2 := by
      unfold κ trialRepetitions
      push_cast
      norm_num
    rw [hcard, hc] at h
    push_cast at h
    have hExp : -2 * ((2 : ℝ) ^ 18 * ((b : ℝ) + 1) ^ 2) * (1 / 64) ^ 2 =
        -128 * ((b : ℝ) + 1) ^ 2 := by ring
    rw [hExp] at h
    simpa only [outcomesLaw, PMF.iid_eq_pi, bad, hc, trialLabelError, mul_assoc, mul_comm ((b : ℝ) + 1) 2,
      ← mul_assoc (2 : ℝ) 2, show (2 : ℝ) * 2 = 4 by norm_num] using h
  have hcontained : estimate ⁻¹' ({label} : Set (ZMod order))ᶜ ⊆ bad := by
    intro ω hω
    by_cases noBad : ω ∈ bad
    · exact noBad
    exfalso
    apply hω
    change estimate ω = label
    apply estimateLabel_of_score_bounds b order horder
    intro i
    have tight (t : Bool) : |(scoreMean (ω (i, t)) : ℝ) - testMean (labelTurns label i.val) t| < 1 / 32 := by
      rw [scoreMean_sub_eq hκ, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h := lt_of_not_ge ((not_exists.mp noBad) (i, t))
      linarith only [h]
    exact ⟨tight false, tight true⟩
  have hfail := (PMF.toOuterMeasure_toReal_mono outcomesLaw hcontained).trans hprob
  have hfailMap : ((outcomesLaw.map estimate).toOuterMeasure ({label} : Set (ZMod order))ᶜ).toReal ≤
      trialLabelError b := by
    rw [PMF.toOuterMeasure_map_apply]
    exact hfail
  have hLaw : outcomesLaw.map estimate = labelEstimateLaw b label := rfl
  rw [hLaw, PMF.toOuterMeasure_toReal_compl, PMF.toOuterMeasure_apply_singleton] at hfailMap
  linarith only [hfailMap]

end LevelledHE.Lib.GTransition

end
