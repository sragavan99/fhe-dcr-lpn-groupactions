module

public import LevelledHE.Statements.lem_column_test
public import LevelledHE.Lib.Tails.Noise
import LevelledHE.Lib.Tails.ColumnLaw
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union

/-! # The revealing and light-word bounds for the column test -/

@[expose] public section

namespace LevelledHE.Lib.Tails

open Cslib Cslib.Probability

private theorem revealing_mass {r d₀ d : ℕ} [Fact r.Prime] (A : PrefixTest r d₀ d)
    (τ γ : ℝ) (hγ : 0 < γ) (hgap : γ ≤ gap A τ) :
    γ / 2 ≤ Pr[replacementNoiseVec r τ d, {f | IsRevealing A γ f}] := by
  classical
  let p := replacementNoiseVec r τ d
  let E : Set (Fin d → ZMod r) := {f | IsRevealing A γ f}
  let diff (f : Fin d → ZMod r) := acc A f - accStar A
  have hgem : gap A τ = |∑ f, (p f).toReal * diff f| := by
    simp only [gap, diff, p, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
  have hdiff (f : Fin d → ZMod r) : |diff f| ≤ 1 := by
    have hf₀ : 0 ≤ acc A f := ENNReal.toReal_nonneg
    have hf₁ : acc A f ≤ 1 := PMF.toReal_apply_le_one _ _
    have hs₀ : 0 ≤ accStar A := ENNReal.toReal_nonneg
    have hs₁ : accStar A ≤ 1 := PMF.toReal_apply_le_one _ _
    dsimp only [diff]
    exact abs_le.mpr ⟨by linarith only [hf₀, hs₁], by linarith only [hf₁, hs₀]⟩
  have hpoint (f : Fin d → ZMod r) :
      |diff f| ≤ (if f ∈ E then (1 : ℝ) else 0) + γ / 2 := by
    by_cases hf : f ∈ E
    · rw [ite_eq_left hf]
      linarith only [hdiff f, hγ]
    · rw [ite_eq_right hf, zero_add]
      change ¬ γ / 2 ≤ |diff f| at hf
      exact le_of_lt (lt_of_not_ge hf)
  have hbound : gap A τ ≤ Pr[p, E] + γ / 2 := calc
    gap A τ = |∑ f, (p f).toReal * diff f| := hgem
    _ ≤ ∑ f, |(p f).toReal * diff f| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ f, (p f).toReal * |diff f| := by
      simp only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ f, (p f).toReal * ((if f ∈ E then (1 : ℝ) else 0) + γ / 2) :=
      Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hpoint f) ENNReal.toReal_nonneg)
    _ = Pr[p, E] + γ / 2 := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← PMF.toOuterMeasure_toReal_eq_sum_ite, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
  change γ / 2 ≤ Pr[p, E]
  linarith only [hgap, hbound]

/-- The column test combines the refreshed-column identity and a one-sided weight bound. -/
theorem column_test_of_hoeffding (hoeffding : Statements.lem_hoeffding) :
    Statements.lem_column_test := by
  intro r _ n τ hτ₀ _ A γ hγ₀ _
  constructor
  · intro f i
    exact ⟨accCol_eq_acc A i f, accCol_eq_accStar A i f⟩
  · intro hgap
    have hrevealing := revealing_mass A τ γ hγ₀ hgap
    refine ⟨hrevealing, fun hτ₁ => ?_⟩
    have hlight := replacement_not_light hoeffding r hτ₀ hτ₁ (4 * n + 1) (by omega)
    have hunion := PMF.toOuterMeasure_toReal_le_add (replacementNoiseVec r τ (4 * n + 1))
      (E := {f | IsRevealing A γ f}) (s := {f | IsRevealing A γ f ∧ IsLight f})
      (t := {f | ¬IsLight f}) (fun f hf => by
        by_cases h : IsLight f
        · exact Or.inl ⟨hf, h⟩
        · exact Or.inr h)
    linarith only [hrevealing, hlight, hunion]

end LevelledHE.Lib.Tails

end
