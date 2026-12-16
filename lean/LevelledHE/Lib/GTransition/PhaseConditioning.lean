module

public import LevelledHE.Lib.GTransition.PhaseEnsemble
public import CslibFrontier.Probability.PMF.Filter

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G Cslib.Probability
open P2 (Density PrimitiveCode QWord equatorialDensity)
open scoped ENNReal

/-- Represent an event probability as the scalar parameter for a Bernoulli law. -/
noncomputable def eventProbability {A : Type*} (p : PMF A) (event : Set A) : Set.Icc (0 : ℝ) 1 :=
  ⟨(p.toOuterMeasure event).toReal, ENNReal.toReal_nonneg,
    by simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one p event)⟩

/-- The fallback distribution is used only for an event of measure zero. -/
noncomputable def conditionOr {A : Type*} (p : PMF A) (event : Set A) (fallback : PMF A) :
    PMF A := by
  classical
  exact if hasPoint : ∃ a ∈ event, a ∈ p.support then p.filter event hasPoint else fallback

private theorem eventProbability_coin_true {A : Type*} (p : PMF A) (event : Set A) :
    PMF.coin (eventProbability p event) true = p.toOuterMeasure event := by
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)).mp
  rw [PMF.coin_apply_toReal]
  rfl

private theorem eventProbability_coin_false {A : Type*} (p : PMF A) (event : Set A) :
    PMF.coin (eventProbability p event) false = p.toOuterMeasure eventᶜ := by
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)).mp
  rw [PMF.coin_apply_toReal, PMF.toOuterMeasure_toReal_compl]
  rfl

private theorem eventProbability_conditionOr {A : Type*} (p : PMF A) (event : Set A)
    (fallback : PMF A) (a : A) :
    p.toOuterMeasure event * conditionOr p event fallback a = event.indicator p a := by
  classical
  unfold conditionOr
  split
  · rename_i hevent
    have hp0 : p.toOuterMeasure event ≠ 0 := by
      obtain ⟨x, hx, hxp⟩ := hevent
      rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
      exact ⟨x, hxp, hx⟩
    rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, mul_left_comm,
      ENNReal.mul_inv_cancel hp0 (PMF.toOuterMeasure_ne_top _ _), mul_one]
  · rename_i hempty
    have hp0 : p.toOuterMeasure event = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      exact fun a ha he => hempty ⟨a, he, ha⟩
    rw [hp0, zero_mul]
    by_cases ha : a ∈ event
    · rw [Set.indicator_of_mem ha]
      exact ((PMF.apply_eq_zero_iff _ _).mpr fun h => hempty ⟨a, ha, h⟩).symm
    · exact (Set.indicator_of_notMem ha p).symm

/-- Sampling the event and then sampling from its conditional distribution recovers the law. -/
theorem conditionOr_coin {A : Type*} (p : PMF A) (event : Set A) (fallback : PMF A) :
    (PMF.coin (eventProbability p event)).bind (fun bad =>
      if bad then conditionOr p event fallback else conditionOr p eventᶜ fallback) = p := by
  classical
  ext a
  rw [PMF.bind_bool_apply, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
    eventProbability_coin_false, eventProbability_coin_true,
    eventProbability_conditionOr, eventProbability_conditionOr]
  by_cases h : a ∈ event <;> simp [h]

/-- The event-labelled law yields the Phase good/bad mixture once its term sums and
completed quantum output agree with the prescribed marginals. -/
theorem phaseRecorded_of_joint {order m : ℕ} (p : PMF (Fin m → Option (ZMod order)))
    (actor : ZMod order) (bits : Fin m → Bool) (target : ℝ)
    (law : PMF (Option (ZMod order) × Density (QWord 1)))
    (joint : PMF ((Fin m → Option (ZMod order)) × (Option (ZMod order) × Density (QWord 1))))
    (hsums : joint.map Prod.fst = p)
    (hactual : PrimitiveCode.recordedState law = PrimitiveCode.recordedState (joint.map Prod.snd))
    (hcompleted : ∀ z ∈ joint.support, z.1 ∉ checkedPhaseBad →
      z.2 = (some (completedPhase actor bits z.1).1, equatorialDensity (completedPhase actor bits z.1).2)) :
    let error := (p.toOuterMeasure checkedPhaseBad).toReal
    ∃ bad : PMF (Option (ZMod order) × Density (QWord 1)),
      PrimitiveCode.recordedState law =
        ((1 - error : ℝ) : ℂ) • PrimitiveCode.recordedState
          ((checkedPhaseGood p actor bits target).map fun (h, φ) => (some h, equatorialDensity φ)) +
        (error : ℂ) • PrimitiveCode.recordedState bad := by
  classical
  dsimp only
  let event := (Prod.fst ⁻¹' checkedPhaseBad :
    Set ((Fin m → Option (ZMod order)) × (Option (ZMod order) × Density (QWord 1))))
  let fallback := joint
  let pbad := conditionOr joint event fallback
  let pgood := conditionOr joint eventᶜ fallback
  let bad := pbad.map Prod.snd
  let good := pgood.map Prod.snd
  have he : joint.toOuterMeasure event = p.toOuterMeasure checkedPhaseBad := by
    rw [← hsums, PMF.toOuterMeasure_map_apply]
  have hm : joint.map Prod.snd =
      (PMF.coin (eventProbability joint event)).bind fun b => if b then bad else good := by
    conv_lhs => rw [← conditionOr_coin joint event fallback]
    rw [PMF.map_bind]
    congr 1
    funext b
    cases b <;> rfl
  refine ⟨bad, ?_⟩
  rw [hactual, hm, recordedState_coin]
  change ((1 - (joint.toOuterMeasure event).toReal : ℝ) : ℂ) • PrimitiveCode.recordedState good +
      ((joint.toOuterMeasure event).toReal : ℂ) • PrimitiveCode.recordedState bad = _
  rw [he]
  congr 1
  by_cases hpossible : ∃ r ∈ checkedPhaseBadᶜ, r ∈ p.support
  · have hj : ∃ z ∈ eventᶜ, z ∈ joint.support := by
      obtain ⟨sums, hsum, hp⟩ := hpossible
      rw [← hsums, PMF.mem_support_map_iff] at hp
      obtain ⟨z, hz, rfl⟩ := hp
      exact ⟨z, hsum, hz⟩
    congr 2
    unfold good pgood conditionOr checkedPhaseGood
    rw [dite_eq_left hj, dite_eq_left hpossible, PMF.map_comp]
    have hfilter : ((joint.filter eventᶜ hj).map Prod.fst) = p.filter checkedPhaseBadᶜ hpossible := by
      change ((joint.filter (Prod.fst ⁻¹' checkedPhaseBadᶜ) hj).map Prod.fst) = _
      subst p
      exact (PMF.filter_map joint Prod.fst checkedPhaseBadᶜ hpossible hj).symm
    rw [← hfilter, PMF.map_comp]
    apply PMF.map_congr_on_support
    intro z hz
    obtain ⟨hg, hs⟩ := (PMF.mem_support_filter_iff _).mp hz
    exact hcompleted z hs hg
  · have hp0 : p.toOuterMeasure checkedPhaseBadᶜ = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      exact fun a ha hgood => hpossible ⟨a, hgood, ha⟩
    have hz : 1 - (p.toOuterMeasure checkedPhaseBad).toReal = 0 := by
      rw [← PMF.toOuterMeasure_toReal_compl, hp0, ENNReal.toReal_zero]
    simp only [hz, Complex.ofReal_zero, zero_smul]

end LevelledHE.Lib.GTransition

end
