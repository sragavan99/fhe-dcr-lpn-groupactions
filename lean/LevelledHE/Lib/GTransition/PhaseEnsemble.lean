module

public import LevelledHE.Lib.GTransition.LatentTerm
public import LevelledHE.Lib.GTransition.Error
public import LevelledHE.Lib.GTransition.Mixture
public import CslibFrontier.Probability.PMF.Union

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G Cslib.Probability
open P2 (bitNat Density PrimitiveCode QWord groupTurns equatorialDensity)
open scoped ENNReal

/-- The independent term sums on the portion of Phase that has seen only correct labels.
A zero coefficient consumes no draw, and `none` represents the first bad trial or exhaustion. -/
noncomputable def checkedPhaseSums {order m : ℕ} [NeZero order] (b J v : ℕ)
    (coefficients : Fin m → ℚ) (failure : Fin m → Set.Icc (0 : ℝ) 1) :
    PMF (Fin m → Option (ZMod order)) :=
  PMF.pi fun k =>
    if coefficients k = 0 then PMF.pure (some 0)
    else runCheckedTerm (checkedLabel b (failure k)) J (coefficients k) (phaseTermCap J v) 0

/-- At least one term has no good completion. -/
def checkedPhaseBad {order m : ℕ} : Set (Fin m → Option (ZMod order)) :=
  {sums | ∃ k, sums k = none}

/-- Union bound over all terms, including the capped trial errors from each nonzero term. -/
theorem checkedPhaseSums_error {order m : ℕ} [NeZero order] (b J v : ℕ)
    (hJ : 1 ≤ J) (hm : m ≤ J) (horder : 2 ≤ order) (hupper : order < 2 ^ b)
    (coefficients : Fin m → ℚ) (failure : Fin m → Set.Icc (0 : ℝ) 1)
    (hfail : ∀ k, (failure k : ℝ) ≤ actionError b) :
    ((checkedPhaseSums (order := order) b J v coefficients failure).toOuterMeasure
      checkedPhaseBad).toReal ≤ phaseExactError b J v := by
  classical
  let p := checkedPhaseSums (order := order) b J v coefficients failure
  let δ := actionError b + trialLabelError b
  let capError := Real.exp (-64 * ((v : ℝ) ^ 2 + 1))
  have hδ : 0 ≤ δ := by unfold δ actionError trialLabelError; positivity
  have he : 0 ≤ capError := Real.exp_nonneg _
  have hEach (k : Fin m) :
      (p.toOuterMeasure {sums | sums k = none}).toReal ≤ (phaseTermCap J v : ℝ) * δ + capError := by
    rw [show {sums : Fin m → Option (ZMod order) | sums k = none} =
        (fun sums => sums k) ⁻¹' {none} from rfl, ← PMF.toOuterMeasure_map_apply]
    unfold p checkedPhaseSums
    rw [PMF.pi_map_eval, PMF.toOuterMeasure_apply_singleton]
    by_cases hk : coefficients k = 0
    · rw [ite_eq_left hk]
      have hn : (none : Option (ZMod order)) ≠ some 0 := by simp
      simp only [PMF.pure_apply, hn, ite_false, ENNReal.toReal_zero]
      positivity
    · rw [ite_eq_right hk]
      refine (runCheckedTerm_error (checkedLabel b (failure k)) (checkedLabel_map_label b (failure k))
        J v hJ horder _ 0).trans ?_
      refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) _)) _
      exact (checkedLabel_bad_le hupper _).trans (add_le_add_left (hfail k) _)
  have hUnion := PMF.toOuterMeasure_toReal_le_card_mul p (Finset.univ : Finset (Fin m))
    (fun k => {sums | sums k = none}) (E := checkedPhaseBad)
    (fun _ hs => let ⟨k, hk⟩ := hs; ⟨k, Finset.mem_univ _, hk⟩) (fun k _ => hEach k)
  simp only [Finset.card_univ, Fintype.card_fin, mul_add, ← mul_assoc] at hUnion
  refine hUnion.trans ?_
  unfold phaseExactError
  have hcap : m * phaseTermCap J v ≤ phaseTrialCap J v := calc
    _ ≤ J * phaseTermCap J v := Nat.mul_le_mul_right _ hm
    _ = _ := by unfold phaseTermCap phaseTrialCap; ring
  have hmR : (m : ℝ) ≤ J := by exact_mod_cast hm
  have hcapR : (m : ℝ) * (phaseTermCap J v : ℝ) ≤ phaseTrialCap J v := by exact_mod_cast hcap
  exact add_le_add (mul_le_mul_of_nonneg_right hcapR hδ) (mul_le_mul_of_nonneg_right hmR he)

/-- A completed vector determines the header and the canonical representative of the accumulated
phase. Values outside the completed event are irrelevant to its conditional law. -/
noncomputable def completedPhase {order m : ℕ} (actor : ZMod order) (bits : Fin m → Bool)
    (sums : Fin m → Option (ZMod order)) : ZMod order × ℝ :=
  let values := fun k => (sums k).getD 0
  let header := ∑ k, values k
  (header, groupTurns (header * actor) + ∑ k, groupTurns ((bitNat (bits k) : ZMod order) * values k))

/-- The good ensemble is obtained by conditioning on successful completion of every term. -/
noncomputable def checkedPhaseGood {order m : ℕ} (p : PMF (Fin m → Option (ZMod order)))
    (actor : ZMod order) (bits : Fin m → Bool) (target : ℝ) : PMF (ZMod order × ℝ) := by
  classical
  exact if h : ∃ result ∈ checkedPhaseBadᶜ, result ∈ p.support then
    (p.filter checkedPhaseBadᶜ h).map (completedPhase actor bits)
  else PMF.pure (0, target)

/-- The completed phases obey the accumulated tolerance after adding the termwise deviations. -/
theorem checkedPhaseGood_support {order m : ℕ} [NeZero order] (b J v : ℕ) (hJ : 1 ≤ J) (hm : m ≤ J)
    (coefficients : Fin m → ℚ) (failure : Fin m → Set.Icc (0 : ℝ) 1)
    (actor : ZMod order) (bits : Fin m → Bool)
    (result : ZMod order × ℝ)
    (hr : result ∈ (checkedPhaseGood (checkedPhaseSums b J v coefficients failure)
      actor bits (phaseTarget coefficients bits)).support) :
    ∃ (ζ : ℝ) (period : ℤ), |ζ| ≤ phaseTolerance J order ∧
      result.2 = groupTurns (result.1 * actor) + phaseTarget coefficients bits + ζ + period := by
  classical
  unfold checkedPhaseGood at hr
  split at hr
  · rw [PMF.mem_support_map_iff] at hr
    obtain ⟨sums, hs, rfl⟩ := hr
    obtain ⟨hgood, hpos⟩ := (PMF.mem_support_filter_iff _).mp hs
    unfold checkedPhaseSums at hpos
    have hterm := (PMF.mem_support_pi_iff _ _).mp hpos
    have hcomplete (k : Fin m) :
        if coefficients k = 0 then (sums k).getD 0 = 0
        else phaseFilter J ((sums k).getD 0) (coefficients k) = true := by
      specialize hterm k
      by_cases hq : coefficients k = 0
      · simp only [hq, ite_true] at hterm ⊢
        rw [PMF.mem_support_pure_iff] at hterm
        simp [hterm]
      · simp only [hq, ite_false] at hterm ⊢
        have hs : sums k ≠ none := fun h => hgood ⟨k, h⟩
        cases he : sums k with
        | none => contradiction
        | some value =>
          simp only [Option.getD_some]
          exact runCheckedTerm_support_filter _ _ _ _ _ _ (he ▸ hterm)
    obtain ⟨ζ, period, hζ, hp⟩ := phase_completed hJ coefficients bits (fun k => (sums k).getD 0) hcomplete
    have hJR : (0 : ℝ) < J := by exact_mod_cast Nat.zero_lt_of_lt hJ
    have hW : 0 ≤ phaseFilterWidth J order := by unfold phaseFilterWidth; positivity
    have hTol : (J : ℝ) * phaseFilterWidth J order = phaseTolerance J order := by
      unfold phaseFilterWidth phaseTolerance
      field_simp
    refine ⟨ζ, period, hζ.trans ?_, ?_⟩
    · rw [← hTol]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hW
    · simp only [completedPhase]
      rw [hp]
      ring
  · rw [PMF.mem_support_pure_iff] at hr
    subst result
    refine ⟨0, 0, by rw [abs_zero]; unfold phaseTolerance; positivity, ?_⟩
    simp [groupTurns]


/-- Turning the checked ensemble identity into the exact Phase error certificate. -/
theorem phaseMixture_of_checked_recorded {order m : ℕ} [NeZero order] (b J v : ℕ)
    (hJ : 1 ≤ J) (hm : m ≤ J) (horder : 2 ≤ order) (hupper : order < 2 ^ b)
    (coefficients : Fin m → ℚ) (failure : Fin m → Set.Icc (0 : ℝ) 1)
    (hfail : ∀ k, (failure k : ℝ) ≤ actionError b)
    (actor : ZMod order) (bits : Fin m → Bool)
    (law bad : PMF (Option (ZMod order) × Density (QWord 1)))
    (hrecorded :
      let sums := checkedPhaseSums (order := order) b J v coefficients failure
      let error := (sums.toOuterMeasure checkedPhaseBad).toReal
      let good := checkedPhaseGood sums actor bits (phaseTarget coefficients bits)
      PrimitiveCode.recordedState law =
        ((1 - error : ℝ) : ℂ) • PrimitiveCode.recordedState
          (good.map fun (header, φ) => (some header, equatorialDensity φ)) +
        (error : ℂ) • PrimitiveCode.recordedState bad) :
    PhaseMixture law actor (phaseTarget coefficients bits) (phaseTolerance J order) (phaseExactError b J v) := by
  let sums := checkedPhaseSums (order := order) b J v coefficients failure
  let error := (sums.toOuterMeasure checkedPhaseBad).toReal
  let good := checkedPhaseGood sums actor bits (phaseTarget coefficients bits)
  have he : error ≤ 1 := by
    change (sums.toOuterMeasure checkedPhaseBad).toReal ≤ (1 : ℝ)
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one sums checkedPhaseBad)
  exact ⟨error, good, bad, ENNReal.toReal_nonneg, he,
    checkedPhaseSums_error b J v hJ hm horder hupper coefficients failure hfail,
    checkedPhaseGood_support b J v hJ hm coefficients failure actor bits, hrecorded⟩

end LevelledHE.Lib.GTransition

end
