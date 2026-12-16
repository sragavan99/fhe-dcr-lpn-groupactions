module

public import LevelledHE.Statements.lem_majority_selections
import LevelledHE.Proofs.lem_hoeffding
import LevelledHE.Lib.Lanes.BundleLaw
import CslibFrontier.Probability.PMF.UniformEval

@[expose] public section

namespace LevelledHE

open Cslib.Probability

theorem lem_majority_selections : Statements.lem_majority_selections := by
  intro α B _ correct a k ha _ hk hgood law votes bound
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hBR : 0 < (B.length : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne B.length))
  have hfloor : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    exact_mod_cast (show (k / 2 : ℕ) * 2 ≤ k by omega)
  let Δ : ℝ := a * (k : ℝ) - ((k / 2 : ℕ) : ℝ)
  have hgap : (k : ℝ) * (a - 1 / 2) ≤ Δ := by
    dsimp [Δ]
    linarith only [hfloor]
  have hpos : 0 < (k : ℝ) * (a - 1 / 2) := mul_pos hkR (sub_pos.mpr ha)
  have hΔ : 0 < Δ := hpos.trans_le hgap
  refine ⟨?_, ?_, fun selections h => ?_⟩
  · -- Each draw contributes one for a failure, with the mean computed over bundle indices.
    let q : PMF (Fin B.length) := PMF.uniformOfFintype _
    let Z (j : Fin B.length) : ℝ := 1 - if correct (B.get j) then 1 else 0
    let S (selections : Fin k → Fin B.length) : ℝ := ∑ i, Z (selections i)
    let ES : ℝ := ∑ selections, (PMF.pi (fun _ => q) selections).toReal * S selections
    have hcount : (∑ j, Z j) = (B.length : ℝ) - (B.filter correct).length := by
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Lib.Lanes.cast_length_filter_ofFn, List.ofFn_get]
    have hsingle : (∑ j, (q j).toReal * Z j) ≤ 1 - a := by
      dsimp only [q]
      rw [PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, hcount,
        div_le_iff₀ hBR]
      linarith only [hgood]
    have hmean : ES ≤ (k : ℝ) * (1 - a) := by
      dsimp only [ES, S]
      rw [PMF.sum_pi_mul_sum (fun _ : Fin k => q) (fun _ => Z)]
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        mul_le_mul_of_nonneg_left hsingle hkR.le
    have hscore (selections : Fin k → Fin B.length) :
        S selections = (k : ℝ) - votes selections := by
      simp only [S, Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_boole, votes]
    have hZ (_i : Fin k) : ∃ b : ℝ, ∀ j ∈ q.support, b ≤ Z j ∧ Z j ≤ b + 1 := by
      refine ⟨0, fun j _ => ?_⟩
      dsimp only [Z]
      split <;> norm_num
    have htail := (lem_hoeffding.1 (Fin k) (fun _ => Fin B.length) (fun _ => q) (fun _ => Z) 1
      (by simpa only [Fintype.card_fin] using hk) (by norm_num) hZ Δ hΔ).1
    change Pr[PMF.pi (fun _ : Fin k => q), {selections | Δ ≤ S selections - ES}] ≤
      Real.exp (-(2 * Δ ^ 2) / ((Fintype.card (Fin k) : ℝ) * (1 : ℝ) ^ 2)) at htail
    rw [Fintype.card_fin, one_pow, mul_one] at htail
    dsimp only [law]
    rw [PMF.iid_eq_pi]
    refine (PMF.toOuterMeasure_toReal_mono _ ?_).trans htail
    intro selections hfail
    change votes selections ≤ k / 2 at hfail
    have hfailR : (votes selections : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by exact_mod_cast hfail
    change Δ ≤ S selections - ES
    rw [hscore]
    dsimp only [Δ]
    linarith only [hfailR, hmean]
  · have hsquare : ((k : ℝ) * (a - 1 / 2)) ^ 2 ≤ Δ ^ 2 :=
      pow_le_pow_left₀ hpos.le hgap _
    apply Real.exp_le_exp.mpr
    change -(2 * Δ ^ 2) / (k : ℝ) ≤ -2 * (k : ℝ) * (a - 1 / 2) ^ 2
    calc
      _ ≤ -(2 * ((k : ℝ) * (a - 1 / 2)) ^ 2) / (k : ℝ) := by
        apply div_le_div_of_nonneg_right _ hkR.le
        linarith only [hsquare]
      _ = _ := by
        field_simp [hkR.ne']
  · omega

end LevelledHE

end
