module

public import LevelledHE.Statements.lem_hoeffding
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Probability.Moments.SubGaussian

/-! Proof of `lem_hoeffding` via finite product concentration and the sub-Gaussian bound. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability MeasureTheory ProbabilityTheory
open scoped NNReal

theorem lem_hoeffding : Statements.lem_hoeffding := by
  constructor
  · intro ι _ _ α _ p Z σ hk hσ hZ Δ hΔ S ES
    let : Nonempty ι := Fintype.card_pos_iff.mp hk
    -- Shifting each score by its lower endpoint leaves the centered sum unchanged.
    choose a ha using hZ
    let W (i : ι) (x : α i) : ℝ := Z i x - a i
    have hW (i : ι) (x : α i) (hx : x ∈ (p i).support) : W i x ∈ Set.Icc 0 σ :=
      ⟨sub_nonneg.mpr (ha i x hx).1, sub_le_iff_le_add'.mpr (ha i x hx).2⟩
    have hmean : (∑ i, ∑ x, (p i x).toReal * W i x) = ES - ∑ i, a i := by
      rw [← PMF.sum_pi_mul_sum]
      simp only [W, Finset.sum_sub_distrib, mul_sub, PMF.sum_toReal_mul_const, ES, S]
    have hshift (ω : ∀ i, α i) :
        (∑ i, W i (ω i)) - (∑ i, ∑ x, (p i x).toReal * W i x) = S ω - ES := by
      rw [hmean]
      simp only [W, Finset.sum_sub_distrib, sub_sub_sub_cancel_right, S]
    constructor
    · simpa only [← le_sub_iff_add_le', hshift, neg_mul] using
        PMF.pi_sum_ge_mean_add p W hσ hW hΔ.le
    · simpa only [hshift, neg_mul] using PMF.pi_sum_abs_sub_mean_ge p W hσ hW hΔ.le
  · intro ι Ω _ _ μ _ Z σ hk hσ hZ hIndep hσZ Δ hΔ S ES
    choose lower hRange using hσZ
    let centered (i : ι) (ω : Ω) : ℝ := Z i ω - ∫ ω', Z i ω' ∂μ
    let varianceBound : ℝ≥0 := (‖σ‖₊ / 2) ^ 2
    have hindepCentered : iIndepFun centered μ :=
      hIndep.comp (fun i x => x - ∫ ω, Z i ω ∂μ) fun _ => measurable_id.sub_const _
    have hmgf (i : ι) : HasSubgaussianMGF (centered i) varianceBound μ := by
      have h := hasSubgaussianMGF_of_mem_Icc (hZ i).aemeasurable (hRange i)
      simpa only [centered, varianceBound, add_sub_cancel_left] using h
    have hmean : ES = ∑ i, ∫ ω, Z i ω ∂μ := by
      exact integral_finsetSum _ fun i _ =>
        Integrable.of_mem_Icc _ _ (hZ i).aemeasurable (hRange i)
    have hsum (ω : Ω) : (∑ i, centered i ω) = S ω - ES := by
      simp only [centered, Finset.sum_sub_distrib, hmean, S]
    have hsumMGF : HasSubgaussianMGF (fun ω => S ω - ES)
        (∑ _ : ι, varianceBound) μ :=
      (HasSubgaussianMGF.sum_of_iIndepFun hindepCentered (fun i _ => hmgf i)).congr
        (ae_of_all _ hsum)
    have hvariance : ((∑ _ : ι, varianceBound : ℝ≥0) : ℝ) =
        Fintype.card ι * (σ / 2) ^ 2 := by
      simp [varianceBound, nsmul_eq_mul, Real.norm_eq_abs, abs_of_pos hσ]
    have hbound : Real.exp (-Δ ^ 2 / (2 * ((∑ _ : ι, varianceBound : ℝ≥0) : ℝ))) =
        Real.exp (-(2 * Δ ^ 2) / (Fintype.card ι * σ ^ 2)) := by
      rw [hvariance]
      congr 1
      have hk' : (0 : ℝ) < Fintype.card ι := by
        exact_mod_cast (show 0 < Fintype.card ι from hk)
      field_simp [hk'.ne', hσ.ne']
    have hupper := hsumMGF.measure_ge_le hΔ.le
    have hlower := hsumMGF.neg.measure_ge_le hΔ.le
    rw [hbound] at hupper hlower
    refine ⟨hupper, ?_⟩
    let up : Set Ω := {ω | Δ ≤ S ω - ES}
    let down : Set Ω := {ω | Δ ≤ -(S ω - ES)}
    have habs : {ω | Δ ≤ |S ω - ES|} = up ∪ down := by
      ext ω
      change Δ ≤ |S ω - ES| ↔ Δ ≤ S ω - ES ∨ Δ ≤ -(S ω - ES)
      rw [abs_eq_max_neg, le_max_iff]
    rw [habs, two_mul]
    exact (measureReal_union_le up down).trans (add_le_add hupper hlower)

end LevelledHE

end
