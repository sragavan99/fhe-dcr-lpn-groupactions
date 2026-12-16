module

public import LevelledHE.Statements.lem_hoeffding
public import LevelledHE.Defs.Prefix
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event

/-! Hoeffding bounds for the support test's Boolean experiments. -/

@[expose] public section

namespace LevelledHE.Lib.SupportTest

open Cslib Cslib.Probability

theorem fractionTrue_tail_le (hoeffding : Statements.lem_hoeffding) (q : PMF Bool)
    {κ : ℕ} (hκ : 1 ≤ κ) {ε : ℝ} (hε : 0 < ε) :
    Pr[PMF.pi (fun _ : Fin κ => q), {o | ε ≤ |fractionTrue o - (q true).toReal|}] ≤
      2 * Real.exp (-2 * (κ : ℝ) * ε ^ 2) := by
  classical
  let Z : Bool → ℝ := fun b => if b = true then 1 else 0
  have hk : 0 < (κ : ℝ) := by exact_mod_cast (show 0 < κ from hκ)
  have hmean :
      (∑ o : Fin κ → Bool, (PMF.pi (fun _ : Fin κ => q) o).toReal * ∑ j, Z (o j)) =
        (κ : ℝ) * (q true).toReal := by
    rw [PMF.sum_pi_mul_sum]
    simp [Z]
  have hfrac (o : Fin κ → Bool) : fractionTrue o = (∑ j, Z (o j)) / (κ : ℝ) := by
    unfold fractionTrue
    congr 1
    rw [← Finset.sum_filter]
    simp
  have hscale (o : Fin κ → Bool) :
      |∑ j, Z (o j) - (κ : ℝ) * (q true).toReal| =
        (κ : ℝ) * |fractionTrue o - (q true).toReal| := by
    rw [hfrac]
    calc
      _ = |(κ : ℝ) * ((∑ j, Z (o j)) / (κ : ℝ) - (q true).toReal)| := by
        congr 1
        field_simp
      _ = _ := by rw [abs_mul, abs_of_pos hk]
  have ht := (hoeffding.1 (Fin κ) (fun _ => Bool) (fun _ => q) (fun _ => Z) 1
    (by simpa using hκ) zero_lt_one
    (fun _ => ⟨0, fun b _ => by cases b <;> norm_num [Z]⟩)
    ((κ : ℝ) * ε) (mul_pos hk hε)).2
  dsimp only at ht
  rw [hmean] at ht
  simp_rw [hscale] at ht
  have hset :
      {o : Fin κ → Bool | (κ : ℝ) * ε ≤ (κ : ℝ) * |fractionTrue o - (q true).toReal|} =
        {o | ε ≤ |fractionTrue o - (q true).toReal|} := by
    ext o
    exact mul_le_mul_iff_right₀ hk
  rw [hset] at ht
  have he :
      -(2 * ((κ : ℝ) * ε) ^ 2) / ((Fintype.card (Fin κ) : ℝ) * 1 ^ 2) =
        -2 * (κ : ℝ) * ε ^ 2 := by
    rw [Fintype.card_fin]
    field_simp
  rwa [he] at ht

theorem fractionTrue_sixteenth_tail_le (hoeffding : Statements.lem_hoeffding) (q : PMF Bool)
    {κ : ℕ} (hκ : 1 ≤ κ) {γ : ℝ} (hγ : 0 < γ) :
    Pr[PMF.pi (fun _ : Fin κ => q), {o | γ / 16 ≤ |fractionTrue o - (q true).toReal|}] ≤
      2 * Real.exp (-((κ : ℝ) * γ ^ 2) / 128) := by
  have h := fractionTrue_tail_le hoeffding q hκ (div_pos hγ (by norm_num : (0 : ℝ) < 16))
  have hexp : -2 * (κ : ℝ) * (γ / 16) ^ 2 = -((κ : ℝ) * γ ^ 2) / 128 := by ring
  rwa [hexp] at h

/-- A union bound over the empirical means of the coordinate experiments for a fixed matrix. -/
theorem supportTest_experiments_tail_le (hoeffding : Statements.lem_hoeffding)
    {r d₀ d k κ : ℕ} [NeZero r] (A : PrefixTest r d₀ d)
    (G : Matrix (Fin k) (Fin d) (ZMod r)) (y : Fin k → ZMod r)
    (hκ : 1 ≤ κ) {γ : ℝ} (hγ : 0 < γ) :
    Pr[PMF.pi (fun i : Fin d => PMF.pi (fun _ : Fin κ => supportTestExperiment A G y i)),
      {o | ∃ i, γ / 16 < |fractionTrue (o i) - (supportTestExperiment A G y i true).toReal|}] ≤
      2 * (d : ℝ) * Real.exp (-((κ : ℝ) * γ ^ 2) / 128) := by
  let q : Fin d → PMF (Fin κ → Bool) := fun i =>
    PMF.pi fun _ : Fin κ => supportTestExperiment A G y i
  let E : Fin d → Set (Fin κ → Bool) := fun i =>
    {o | γ / 16 < |fractionTrue o - (supportTestExperiment A G y i true).toReal|}
  have h := PMF.toOuterMeasure_toReal_piFin_exists_le q E
  rw [PMF.piFin_eq_pi] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ _ : Fin d, (2 * Real.exp (-((κ : ℝ) * γ ^ 2) / 128)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans ?_ (fractionTrue_sixteenth_tail_le hoeffding
        (supportTestExperiment A G y i) hκ hγ)
      exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        ((q i).toOuterMeasure.mono fun o hx => by
          change γ / 16 < |fractionTrue o - (supportTestExperiment A G y i true).toReal| at hx
          change γ / 16 ≤ |fractionTrue o - (supportTestExperiment A G y i true).toReal|
          exact hx.le)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end LevelledHE.Lib.SupportTest

end
