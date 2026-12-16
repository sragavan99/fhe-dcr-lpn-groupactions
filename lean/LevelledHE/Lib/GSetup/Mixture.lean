module

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.PMF.Pointwise
public import CslibFrontier.Probability.PMF.Event

@[expose] public section

namespace LevelledHE.Lib.GSetup

open Cslib.Probability
open scoped ENNReal

/-- Pointwise domination of a probability mass times an ideal law gives a coin decomposition. -/
theorem exists_coin_bind_of_le {α : Type*} (actual ideal : PMF α)
    {q : ℝ≥0∞} (hq : q ≤ 1) (h : ∀ x, q * ideal x ≤ actual x) :
    ∃ (p : Set.Icc (0 : ℝ) 1) (bad : PMF α),
      (p : ℝ) = 1 - q.toReal ∧ actual = (PMF.coin p).bind fun b => if b then bad else ideal := by
  have hqfin : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  have hqr : q.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 - q.toReal, sub_nonneg.mpr hqr, by
    linarith only [ENNReal.toReal_nonneg (a := q)]⟩
  let rest := fun x => actual x - q * ideal x
  have hsplit (x : α) : rest x + q * ideal x = actual x := tsub_add_cancel_of_le (h x)
  have hsum : (∑' x, rest x) = 1 - q := by
    have ht : (∑' x, (rest x + q * ideal x)) = ∑' x, actual x := tsum_congr hsplit
    rw [tsum_add, ENNReal.tsum_mul_left, ideal.tsum_coe, mul_one, actual.tsum_coe] at ht
    rw [← ht, ENNReal.add_sub_cancel_right hqfin]
  have hp₁ : PMF.coin p true = 1 - q := by
    rw [PMF.coin_apply, ite_eq_left rfl]
    change ENNReal.ofReal (1 - q.toReal) = 1 - q
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hqfin]
  have hp₀ : PMF.coin p false = q := by
    rw [PMF.coin_apply, ite_eq_right Bool.false_ne_true]
    change ENNReal.ofReal (1 - (1 - q.toReal)) = q
    rw [sub_sub_cancel, ENNReal.ofReal_toReal hqfin]
  by_cases he : q = 1
  · refine ⟨p, actual, rfl, PMF.ext fun x => ?_⟩
    rw [PMF.bind_bool_apply, hp₁, hp₀, he]
    simp only [tsub_self, zero_mul, zero_add, one_mul, Bool.false_eq_true, ↓reduceIte]
    have hr : rest x = 0 := tsum_eq_zero_iff.mp (by simpa only [he, tsub_self] using hsum) x
    simpa only [hr, he, zero_add, one_mul] using (hsplit x).symm
  · have hnonzero : (1 - q : ℝ≥0∞) ≠ 0 := fun hz =>
      he (le_antisymm hq (tsub_eq_zero_iff_le.mp hz))
    have hfinite : (1 - q : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    let bad : PMF α := ⟨fun x => rest x * (1 - q)⁻¹, CompleteLattice.summable.hasSum_iff.mpr (by
      rw [ENNReal.tsum_mul_right, hsum, ENNReal.mul_inv_cancel hnonzero hfinite])⟩
    refine ⟨p, bad, rfl, PMF.ext fun x => ?_⟩
    rw [PMF.bind_bool_apply, hp₁, hp₀, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
    change actual x = (1 - q) * (rest x * (1 - q)⁻¹) + q * ideal x
    rw [mul_left_comm, ENNReal.mul_inv_cancel hnonzero hfinite, mul_one, hsplit]

/-- A kernel which has an exact output on an event assigns at least that event's mass to
the exact law. -/
theorem event_mul_apply_le_bind {α β : Type*} (law : PMF α) (s : Set α)
    (f : α → PMF β) (ideal : PMF β) (h : ∀ a ∈ law.support, a ∈ s → f a = ideal)
    (x : β) :
    law.toOuterMeasure s * ideal x ≤ law.bind f x := by
  classical
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right, PMF.bind_apply]
  apply tsum_le_tsum
  intro a
  dsimp only
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha]
    by_cases hsup : a ∈ law.support
    · rw [h a hsup ha]
    · simp only [(PMF.apply_eq_zero_iff _ _).mpr hsup, zero_mul, le_refl]
  · simp only [Set.indicator_of_notMem ha, zero_mul, zero_le]

/-- Sequentially combining a dominated input law and dominated continuations multiplies
their retained ideal masses. Only ideal-supported continuations are needed. -/
theorem mul_le_bind_apply {α β : Type*} (actual ideal : PMF α)
    {q r : ℝ≥0∞} (h₁ : ∀ a, q * ideal a ≤ actual a) {f g : α → PMF β}
    (h₂ : ∀ a ∈ ideal.support, ∀ b, r * g a b ≤ f a b) (b : β) :
    q * r * (ideal.bind g) b ≤ (actual.bind f) b := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  dsimp only
  by_cases ha : a ∈ ideal.support
  · have hm := mul_le_mul' (h₁ a) (h₂ a ha b)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hm
  · simp only [(PMF.apply_eq_zero_iff _ _).mpr ha, zero_mul, mul_zero, zero_le]

end LevelledHE.Lib.GSetup
end
