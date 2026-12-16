module

public import LevelledHE.Statements.lem_chernoff
import CslibFrontier.Probability.Chernoff

/-! Proof of `lem_chernoff` via Chernoff bounds on the finite product law. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability

theorem lem_chernoff : Statements.lem_chernoff := by
  intro ι _ _ α _ p Z hZ S ES
  have hscore (i : ι) (x : α i) (hx : x ∈ (p i).support) : Z i x ∈ Set.Icc 0 1 := by
    rcases hZ i x hx with h | h
    · rw [h]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [h]
      exact ⟨zero_le_one, le_rfl⟩
  have hmean : ES = ∑ i, ∑ x, (p i x).toReal * Z i x := PMF.sum_pi_mul_sum p Z
  have hterm (ω : ∀ i, α i) : 0 ≤ (PMF.pi p ω).toReal * S ω := by
    by_cases hω : ω ∈ (PMF.pi p).support
    · refine mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun i _ => ?_)
      exact (hscore i (ω i) ((PMF.mem_support_pi_iff p ω).mp hω i)).1
    · rw [(_root_.PMF.apply_eq_zero_iff (PMF.pi p) ω).2 hω, ENNReal.toReal_zero, zero_mul]
  have hmean_nonneg : 0 ≤ ES := Finset.sum_nonneg fun ω _ => hterm ω
  have hupper (Δ μ : ℝ) (hΔ : 0 < Δ) (hES : ES ≤ μ) (hμ : μ ≤ Δ) :
      Pr[PMF.pi p, {ω | Δ ≤ S ω}] ≤ Real.exp (-μ) * (Real.exp 1 * μ / Δ) ^ Δ := by
    rcases (hmean_nonneg.trans hES).eq_or_lt with hμ_zero | hμ_pos
    · -- A supported outcome in this tail would contribute a strictly positive term to ES.
      have hES_zero : ES = 0 := le_antisymm (hES.trans_eq hμ_zero.symm) hmean_nonneg
      have hprob : (PMF.pi p).toOuterMeasure {ω | Δ ≤ S ω} = 0 := by
        rw [_root_.PMF.toOuterMeasure_apply_eq_zero_iff]
        rw [Set.disjoint_left]
        intro ω hω htail
        have hmass := ENNReal.toReal_pos hω (_root_.PMF.apply_ne_top (PMF.pi p) ω)
        have hcontrib := mul_pos hmass (hΔ.trans_le htail)
        have hle : (PMF.pi p ω).toReal * S ω ≤ ES :=
          Finset.single_le_sum (fun x _ => hterm x) (Finset.mem_univ ω)
        exact (hcontrib.trans_le hle).ne' hES_zero
      rw [hprob, ENNReal.toReal_zero, ← hμ_zero, mul_zero, zero_div, Real.zero_rpow hΔ.ne', mul_zero]
    · have hquot : 0 < Δ / μ := div_pos hΔ hμ_pos
      have hratio : 1 ≤ Δ / μ := (le_div_iff₀ hμ_pos).mpr (by simpa only [one_mul] using hμ)
      have hparam : 0 ≤ Real.log (Δ / μ) := Real.log_nonneg hratio
      refine (PMF.pi_sum_ge_le_exp p Z hscore hparam Δ).trans ?_
      rw [← hmean, Real.exp_log hquot, Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      calc
        -Real.log (Δ / μ) * Δ + ES * (Δ / μ - 1) ≤
            -Real.log (Δ / μ) * Δ + μ * (Δ / μ - 1) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hES (sub_nonneg.mpr hratio)) _
        _ = -μ + Real.log (Real.exp 1 * μ / Δ) * Δ := by
          have hcancel : μ * (Δ / μ - 1) = Δ - μ := by
            rw [mul_sub, mul_div_cancel₀ _ hμ_pos.ne', mul_one]
          rw [hcancel, Real.log_div hΔ.ne' hμ_pos.ne',
            Real.log_div (mul_ne_zero (Real.exp_ne_zero _) hμ_pos.ne') hΔ.ne',
            Real.log_mul (Real.exp_ne_zero _) hμ_pos.ne', Real.log_exp]
          ring
  refine ⟨⟨fun Δ hΔ hES => hupper Δ ES hΔ le_rfl hES, hupper⟩, ?_⟩
  · intro Δ hΔ hES
    have hES_pos := hΔ.trans hES
    have hδ : 0 ≤ Δ / ES := div_nonneg hΔ.le hES_pos.le
    have hδ₁ : Δ / ES ≤ 1 :=
      (div_le_iff₀ hES_pos).mpr (by simpa only [one_mul] using hES.le)
    have h := PMF.pi_sum_abs_sub_mean_ge_mul p Z hscore hδ hδ₁
    rw [← hmean] at h
    have hcancel : (Δ / ES) ^ 2 * ES / 3 = Δ ^ 2 / (3 * ES) := by
      field_simp [hES_pos.ne']
    simpa only [div_mul_cancel₀ _ hES_pos.ne', hcancel, S] using h

end LevelledHE

end
