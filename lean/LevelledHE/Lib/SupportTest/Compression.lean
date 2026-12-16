module

public import LevelledHE.Statements.lem_compression_variance
public import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Expect

/-! The mean and the Chebyshev bound for a support test experiment over a uniform matrix. -/

@[expose] public section

namespace LevelledHE.Lib.SupportTest

open Cslib Cslib.Probability
open scoped BigOperators Matrix

private theorem toReal_apply_bounds {α : Type*} (q : PMF α) (a : α) :
    0 ≤ (q a).toReal ∧ (q a).toReal ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one a)⟩

private theorem variance_le_quarter {α : Type*} [Fintype α] [Nonempty α]
    (F : α → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    (𝔼 x, (F x - 𝔼 y, F y) ^ 2) ≤ 1 / 4 := by
  have hvar : (𝔼 x, (F x - 𝔼 y, F y) ^ 2) =
      (𝔼 x, F x ^ 2) - (𝔼 x, F x) ^ 2 := by
    simp only [sub_sq', Finset.expect_sub_distrib, Finset.expect_add_distrib,
      Fintype.expect_const, ← Finset.mul_expect, ← Finset.expect_mul]
    ring
  rw [hvar]
  have hsq : (𝔼 x, F x ^ 2) ≤ 𝔼 x, F x :=
    Finset.expect_le_expect fun x _ => by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (hF x).2 (hF x).1
  linarith only [hsq, sq_nonneg ((𝔼 x, F x) - 1 / 2)]

private theorem event_probability_le_expect_div {α : Type*} [Fintype α] (p : PMF α)
    (F : α → ℝ) (hF : ∀ x, 0 ≤ F x) {t : ℝ} (ht : 0 < t) :
    (p.toOuterMeasure {x | t ≤ F x}).toReal ≤ (∑ x, (p x).toReal * F x) / t := by
  classical
  apply (le_div_iff₀ ht).2
  rw [PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  change (p x).toReal * (if t ≤ F x then 1 else 0) * t ≤ (p x).toReal * F x
  by_cases hx : t ≤ F x
  · simpa only [ite_eq_left hx, mul_one] using mul_le_mul_of_nonneg_left hx ENNReal.toReal_nonneg
  · simp only [ite_eq_right hx, mul_zero, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (hF x)

private theorem uniform_weighted_sum_eq_expect {α : Type*} [Fintype α] [Nonempty α]
    (F : α → ℝ) : (∑ x, (PMF.uniformOfFintype α x).toReal * F x) = 𝔼 x, F x := by
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    inv_mul_eq_div, Fintype.expect_eq_sum_div_card, Finset.sum_div]

/-- The probability that the conditional acceptance mean for a coordinate differs from its
uncompressed mean by more than `γ/16`, over a uniform unconditioned syndrome matrix. -/
theorem supportTest_experiment_deviation_le
    (compression : Statements.lem_compression_variance)
    {r : ℕ} [Fact r.Prime] (n : ℕ) (A : PrefixTest r (2 * n + 1) (4 * n + 1))
    (f : Fin (4 * n + 1) → ZMod r) (i : Fin (4 * n + 1)) {γ : ℝ} (hγ : 0 < γ) :
    Pr[PMF.uniformOfFintype (Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r)),
      {G | γ / 16 < |(supportTestExperiment A G (G *ᵥ f) i true).toReal - accCol A i f|}] ≤
      64 * γ⁻¹ ^ 2 * (r : ℝ) ^ (-(n : ℤ)) := by
  let F : Matrix (Fin (2 * n + 1)) (Fin (4 * n + 1)) (ZMod r) → ℝ := fun X =>
    ((replaceCol X i).bind fun X' => A X' (X *ᵥ f)) true |>.toReal
  let Fbar : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r) → ℝ := fun G =>
    ∑ M, (uniformRankMatrix r (2 * n + 1) (3 * n + 1) (2 * n + 1) M).toReal * F (M * G)
  have hF (X) : 0 ≤ F X ∧ F X ≤ 1 := toReal_apply_bounds _ _
  have hacc : accCol A i f = 𝔼 X, F X := by
    rw [accCol, PMF.bind_apply_toReal]
    exact uniform_weighted_sum_eq_expect F
  have hbar (G) : (supportTestExperiment A G (G *ᵥ f) i true).toReal = Fbar G := by
    simp only [Fbar, F, supportTestExperiment, PMF.bind_apply_toReal, Matrix.mulVec_mulVec]
  obtain ⟨hmean, hvar⟩ := compression r (4 * n + 1) (2 * n + 1) (3 * n + 1)
    (by omega) (by omega) F hF
  change (𝔼 G, Fbar G) = (𝔼 X, F X) at hmean
  change (𝔼 G, (Fbar G - 𝔼 G', Fbar G') ^ 2) ≤
    (r : ℝ) ^ (-(((3 * n + 1 : ℕ) : ℤ) - ((2 * n + 1 : ℕ) : ℤ))) *
      (𝔼 X, (F X - 𝔼 X', F X') ^ 2) at hvar
  have hexp : ((3 * n + 1 : ℕ) : ℤ) - ((2 * n + 1 : ℕ) : ℤ) = (n : ℤ) := by omega
  rw [hmean, ← hacc, hexp] at hvar
  have hvar' : (𝔼 G, (Fbar G - accCol A i f) ^ 2) ≤ (r : ℝ) ^ (-(n : ℤ)) * (1 / 4) :=
    hvar.trans (mul_le_mul_of_nonneg_left
      (by simpa only [← hacc] using variance_le_quarter F hF) (by positivity))
  have hδ : 0 < γ / 16 := div_pos hγ (by norm_num)
  let U := PMF.uniformOfFintype (Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
  let Y := fun G => (Fbar G - accCol A i f) ^ 2
  have hm := event_probability_le_expect_div U Y (fun _ => sq_nonneg _) (sq_pos_of_pos hδ)
  dsimp only [U] at hm
  rw [uniform_weighted_sum_eq_expect] at hm
  calc
    _ ≤ (U.toOuterMeasure {G | (γ / 16) ^ 2 ≤ Y G}).toReal := by
      refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (U.toOuterMeasure.mono fun G hG => ?_)
      change γ / 16 < |(supportTestExperiment A G (G *ᵥ f) i true).toReal - accCol A i f| at hG
      rw [hbar] at hG
      change (γ / 16) ^ 2 ≤ (Fbar G - accCol A i f) ^ 2
      rw [sq_le_sq, abs_of_pos hδ]
      exact hG.le
    _ ≤ (𝔼 G, Y G) / (γ / 16) ^ 2 := hm
    _ ≤ ((r : ℝ) ^ (-(n : ℤ)) * (1 / 4)) / (γ / 16) ^ 2 :=
      div_le_div_of_nonneg_right hvar' (sq_nonneg _)
    _ = _ := by
      field_simp
      ring

end LevelledHE.Lib.SupportTest

end
