module

public import LevelledHE.Statements.lem_support_test
public import LevelledHE.Lib.SupportTest.Compression
public import LevelledHE.Lib.SupportTest.Decoding
public import LevelledHE.Lib.SupportTest.Estimates
public import LevelledHE.Lib.SupportTest.SupportColumns
import LevelledHE.Proofs.lem_column_test
import LevelledHE.Proofs.lem_compression_variance
import LevelledHE.Proofs.lem_hoeffding
import LevelledHE.Proofs.lem_syndrome
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-! The support test's failure bound, combining the uniform-matrix estimates, one statistical
distance transfer, and the conditional sampling bound. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability
open Lib.SupportTest
open scoped Matrix

theorem lem_support_test : Statements.lem_support_test := by
  intro r _ hr n τ hτ₀ hτ₁ A γ hγ hγ₁ _ f hf hlight κ hκ aStar haStar
  by_cases hn₀ : n = 0
  · subst n
    refine (PMF.toOuterMeasure_toReal_le_one _ _).trans ?_
    simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_one, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    linarith [sq_nonneg (γ⁻¹), Real.exp_nonneg (-((κ : ℝ) * γ ^ 2) / 128)]
  have hn : 1 ≤ n := by omega
  let Mat := Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r)
  let U : PMF Mat := PMF.uniformOfFintype Mat
  let R : PMF Mat := uniformRankMatrix r (3 * n + 1) (4 * n + 1) (3 * n + 1)
  let aBar (G : Mat) (i : Fin (4 * n + 1)) :=
    (supportTestExperiment A G (G *ᵥ f) i true).toReal
  let badMean (i : Fin (4 * n + 1)) : Set Mat :=
    {G | γ / 16 < |aBar G i - accCol A i f|}
  let badColumns : Set Mat :=
    {G | ¬ LinearIndependent (ZMod r) (fun j : wordSupport f => fun a => G a j)}
  let pre : Set Mat := {G | (∀ i, |aBar G i - accCol A i f| ≤ γ / 16) ∧
    LinearIndependent (ZMod r) (fun j : wordSupport f => fun a => G a j)}
  have hmean : Pr[U, {G | ∃ i, G ∈ badMean i}] ≤
      ((4 * n + 1 : ℕ) : ℝ) * (64 * γ⁻¹ ^ 2 * (r : ℝ) ^ (-(n : ℤ))) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      PMF.toOuterMeasure_toReal_le_card_mul U Finset.univ badMean
        (E := {G | ∃ i, G ∈ badMean i})
        (fun _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩)
        (fun i _ => supportTest_experiment_deviation_le lem_compression_variance n A f i hγ)
  have hcols : Pr[U, badColumns] ≤ (r : ℝ) ^ (-(n : ℤ)) / 2 :=
    supportColumns_dependent_le lem_syndrome hr n f hlight
  have hU : Pr[U, preᶜ] ≤
      ((4 * n + 1 : ℕ) : ℝ) * (64 * γ⁻¹ ^ 2 * (r : ℝ) ^ (-(n : ℤ))) +
        (r : ℝ) ^ (-(n : ℤ)) / 2 := by
    refine (PMF.toOuterMeasure_toReal_le_add U
      (s := {G | ∃ i, G ∈ badMean i}) (t := badColumns) ?_).trans (add_le_add hmean hcols)
    intro G hG
    change ¬ ((∀ i, |aBar G i - accCol A i f| ≤ γ / 16) ∧
      LinearIndependent (ZMod r) (fun j : wordSupport f => fun a => G a j)) at hG
    push Not at hG
    by_cases hm : ∃ i, G ∈ badMean i
    · exact Or.inl hm
    · right
      exact hG (fun i => le_of_not_gt (fun hi => hm ⟨i, hi⟩))
  have hclose : CloseTo R U (ENNReal.ofReal ((r : ℝ) ^ (-(n : ℤ)) / 2)) := by
    have hc := (lem_syndrome r n hn).2.2.1 (3 * n + 1) (by omega)
    have he : ((3 * n + 1 : ℕ) : ℤ) - (4 * (n : ℤ) + 1) = -(n : ℤ) := by omega
    rw [he] at hc
    have hr₃ : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast three_le_prime_ne_two hr
    exact hc.mono (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hr₃])))
  have hR : Pr[R, preᶜ] ≤
      (64 * ((4 * n + 1 : ℕ) : ℝ) * γ⁻¹ ^ 2 + 1) * (r : ℝ) ^ (-(n : ℤ)) := by
    have hdiff := (abs_le.mp (hclose.abs_toReal_sub_le (by positivity) preᶜ)).2
    calc
      _ ≤ ((4 * n + 1 : ℕ) : ℝ) * (64 * γ⁻¹ ^ 2 * (r : ℝ) ^ (-(n : ℤ))) +
          (r : ℝ) ^ (-(n : ℤ)) / 2 + (r : ℝ) ^ (-(n : ℤ)) / 2 := by
        linarith only [hdiff, hU]
      _ = _ := by ring
  have hcol := (lem_column_test r n τ hτ₀ hτ₁ A γ hγ hγ₁).1 f
  let ε := 2 * ((4 * n + 1 : ℕ) : ℝ) * Real.exp (-((κ : ℝ) * γ ^ 2) / 128)
  have hstep (G : Mat) (hG : G ∈ pre) :
      Pr[supportTest A κ γ aStar G (G *ᵥ f), {o | o ≠ some f}] ≤ ε := by
    rw [supportTest, PMF.toOuterMeasure_map_apply]
    refine le_trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono ?_)) (supportTest_experiments_tail_le lem_hoeffding A G
        (G *ᵥ f) hκ hγ)
    intro o ho
    change ∃ i, γ / 16 < |fractionTrue (o i) - aBar G i|
    by_contra h
    have hobs (i) : |fractionTrue (o i) - aBar G i| ≤ γ / 16 :=
      le_of_not_gt fun hi => h ⟨i, hi⟩
    have hS := supportEstimate_eq_wordSupport A hγ f hf o (aBar G) haStar hG.1 hobs hcol
    apply ho
    change supportTestDecode G (G *ᵥ f) (supportEstimate γ aStar o) = some f
    rw [hS]
    exact supportTestDecode_eq_some G f hlight hG.2
  exact (PMF.toOuterMeasure_bind_failure_toReal_le R
    (fun G => supportTest A κ γ aStar G (G *ᵥ f)) pre {o | o ≠ some f}
    (error := ε) (by dsimp only [ε]; positivity) (fun G _ => hstep G)).trans
      (add_le_add hR (le_refl ε))

end LevelledHE

end
