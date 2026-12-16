module

public import LevelledHE.Statements.lem_chernoff
public import LevelledHE.Statements.lem_param_asymptotics
public import LevelledHE.Sanity.Hybrids
public import LevelledHE.Sanity.Params
public import LevelledHE.Lib.Reductions.Prefix
public import CslibFrontier.Probability.PMF.ToReal
import LevelledHE.Lib.Params.Growth

/-! The probability that a replacement-noise mask exceeds its weight cap. -/

@[expose] public section

namespace LevelledHE.Lib.Reductions

open Cslib.Crypto Cslib.Probability Filter
open scoped Classical

private def nonzeroIndicator {r : ℕ} (x : ZMod r) : ℝ := if x = 0 then 0 else 1

private theorem hammingNorm_eq_sum_nonzeroIndicator {r d : ℕ} (f : Fin d → ZMod r) :
    (hammingNorm f : ℝ) = ∑ i, nonzeroIndicator (f i) := by
  rw [hammingNorm, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = 0 <;> simp [nonzeroIndicator, h]

private theorem sum_nonzeroIndicator {r : ℕ} [NeZero r] {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∑ x : ZMod r, (replacementNoise r τ x).toReal * nonzeroIndicator x = tauBar r τ := by
  classical
  let p := replacementNoise r τ
  calc
    ∑ x : ZMod r, (p x).toReal * nonzeroIndicator x =
        ∑ x : ZMod r, ((p x).toReal - if x = 0 then (p 0).toReal else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x = 0 <;> simp [nonzeroIndicator, h]
    _ = 1 - (p 0).toReal := by
      rw [Finset.sum_sub_distrib, PMF.sum_toReal]
      simp
    _ = tauBar r τ := by
      rw [show p 0 = replacementNoise r τ 0 by rfl]
      rw [Sanity.Prefix.replacementNoise_apply_zero_eq r hτ0 hτ1]
      ring

/-- Chernoff bounds the probability that a raw replacement-noise mask is changed by the cap. -/
theorem replacementNoiseVec_weight_tail (hchernoff : Statements.lem_chernoff)
    (r d w : ℕ) [NeZero r] (hr : 2 ≤ r) (hd : 0 < d) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hw : ⌈2 * (d : ℝ) * tauBar r τ⌉₊ ≤ w) :
    Pr[replacementNoiseVec r τ d, {f | w < hammingNorm f}] ≤
      (Real.exp 1 / 4) ^ ((d : ℝ) * tauBar r τ) := by
  classical
  let p : Fin d → PMF (ZMod r) := fun _ => replacementNoise r τ
  let Z : Fin d → ZMod r → ℝ := fun _ => nonzeroIndicator
  let S := fun f : Fin d → ZMod r => ∑ i, Z i (f i)
  have hbits : ∀ i, ∀ x ∈ (p i).support, Z i x = 0 ∨ Z i x = 1 := by
    intro i x _
    by_cases h : x = 0 <;> simp [Z, nonzeroIndicator, h]
  have hmean : ∑ f, (PMF.pi p f).toReal * S f = (d : ℝ) * tauBar r τ := by
    simp only [S, Z, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [PMF.sum_pi_mul_eval]
    simp only [p, sum_nonzeroIndicator hτ0.le hτ1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  let μ : ℝ := (d : ℝ) * tauBar r τ
  let Δ : ℝ := 2 * μ
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : 0 < (r : ℝ) := by linarith
  have hcoef : 0 < 1 - 1 / (r : ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ hr₀).2 (by linarith))
  have hμ : 0 < μ := by unfold μ tauBar; positivity
  have hΔ : 0 < Δ := by unfold Δ; positivity
  have hμΔ : μ ≤ Δ := by dsimp only [Δ]; linarith
  have htail := (hchernoff (Fin d) (fun _ => ZMod r) p Z hbits).1.1 Δ hΔ (hmean.symm ▸ hμΔ)
  change Pr[PMF.pi p, {f | Δ ≤ S f}] ≤ Real.exp (-(∑ f, (PMF.pi p f).toReal * S f)) *
    (Real.exp 1 * (∑ f, (PMF.pi p f).toReal * S f) / Δ) ^ Δ at htail
  rw [hmean] at htail
  have hsub : {f : Fin d → ZMod r | w < hammingNorm f} ⊆ {f | Δ ≤ S f} := by
    intro f hf
    change w < hammingNorm f at hf
    change Δ ≤ (∑ i, nonzeroIndicator (f i))
    rw [← hammingNorm_eq_sum_nonzeroIndicator]
    have hcap : Δ ≤ (w : ℝ) := by
      unfold Δ μ
      rw [← mul_assoc]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hw)
    exact hcap.trans (Nat.cast_le.mpr hf.le)
  have heq : Real.exp 1 * μ / Δ = Real.exp 1 / 2 := by
    dsimp only [Δ]
    field_simp [hμ.ne']
  change Pr[PMF.pi p, {f | Δ ≤ S f}] ≤ Real.exp (-μ) * (Real.exp 1 * μ / Δ) ^ Δ at htail
  rw [heq] at htail
  refine (PMF.toOuterMeasure_toReal_mono (PMF.pi p) hsub).trans (htail.trans_eq ?_)
  rw [show Δ = 2 * μ from rfl, Real.rpow_mul (by positivity),
    show -μ = (-1) * μ by ring, Real.exp_mul, ← Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_two, Real.exp_neg]
  congr 1
  field_simp
  norm_num

theorem params_mask_weight_tail (hchernoff : Statements.lem_chernoff)
    {α θ δ' : ℚ} {lam r : ℕ} [NeZero r] (hsetup : SetupTests α θ δ' lam)
    (hr : r ∈ (params α θ δ' lam).Rlist) :
    Pr[replacementNoiseVec r ((params α θ δ' lam).tau r) ((params α θ δ' lam).d r),
        {f | (params α θ δ' lam).w r < hammingNorm f}] ≤
      (Real.exp 1 / 4) ^
        (((params α θ δ' lam).d r : ℝ) * tauBar r ((params α θ δ' lam).tau r)) := by
  refine replacementNoiseVec_weight_tail hchernoff r _ _ (prime_and_ne_two_of_mem_Rlist hr).1.two_le
    (by unfold SchemeParams.d; omega) (params_tau_pos α θ δ' lam r)
    ((hsetup.tau_lt r hr).le.trans (by norm_num)) ?_
  rw [Sanity.Params.w_eq]
  apply Nat.ceil_mono
  unfold tauBar
  ring_nf
  exact le_rfl

/-- Extending the mask-tail bound by zero on failed setups gives a negligible function. -/
theorem negligible_params_mask_weight_bound (hParams : Statements.lem_param_asymptotics)
    {εD δ εL : ℝ} {α θ δ' : ℚ} (hT : IsTemplate εD δ εL α θ δ')
    (r : ℕ → ℕ) (hr : ∀ lam, SetupTests α θ δ' lam → r lam ∈ (params α θ δ' lam).Rlist) :
    Negligible fun lam =>
      if SetupTests α θ δ' lam then
        Real.toNNReal ((Real.exp 1 / 4) ^
          (((params α θ δ' lam).d (r lam) : ℝ) * tauBar (r lam) ((params α θ δ' lam).tau (r lam))))
      else 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsetup, -, -, -, hdt, -⟩ :=
    hParams εD δ εL α θ δ' hT
  let f := fun lam =>
    ((params α θ δ' lam).d (r lam) : ℝ) * tauBar (r lam) ((params α θ δ' lam).tau (r lam))
  have hdom (M : ℝ) : ∀ᶠ lam : ℕ in atTop, M * Real.logb 2 (lam : ℝ) ≤ f lam := by
    have hevent : ∀ᶠ lam : ℕ in atTop, (2 * M) * Real.logb 2 (lam : ℝ) ≤
        ((params α θ δ' lam).d (r lam) : ℝ) * (params α θ δ' lam).tau (r lam) := by
      apply eventually_mul_logb_le_of_le_div
      filter_upwards [hdt (2 * M), hsetup, eventually_gt_atTop 0,
        tendsto_logb_two_nat.eventually_gt_atTop 0] with lam hdt hsetup hl hlog
      have hτ := params_tau_pos α θ δ' lam (r lam)
      exact (hdt _ (hr lam hsetup)).trans (div_le_div_of_nonneg_left (by positivity) hlog
        (Lib.Params.logSize_le_logLam lam hl))
    filter_upwards [hevent, hsetup] with lam hlam ht
    have hr' : (2 : ℝ) ≤ r lam := by
      exact_mod_cast (prime_and_ne_two_of_mem_Rlist (hr lam ht)).1.two_le
    have hr₀ : 0 < (r lam : ℝ) := by linarith
    have hhalf : 1 / (r lam : ℝ) ≤ 1 / 2 :=
      (div_le_iff₀ hr₀).2 (by linarith)
    have hτ := params_tau_pos α θ δ' lam (r lam)
    have hmul := mul_le_mul_of_nonneg_right
      (show (1 / 2 : ℝ) ≤ 1 - 1 / (r lam : ℝ) by linarith)
      (show 0 ≤ ((params α θ δ' lam).d (r lam) : ℝ) * (params α θ δ' lam).tau (r lam) by positivity)
    dsimp only [f, tauBar]
    linarith only [hlam, hmul]
  have hb : (1 : ℝ) < 4 / Real.exp 1 :=
    (lt_div_iff₀ (Real.exp_pos _)).mpr (by linarith [Real.exp_one_lt_three])
  apply negligible_of_le (negligible_rpow_neg_of_eventually_mul_logb_le hb hdom)
  intro lam
  split_ifs with h
  · change Real.toNNReal ((Real.exp 1 / 4) ^ f lam) ≤ Real.toNNReal ((4 / Real.exp 1) ^ (-f lam))
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  · exact zero_le

end LevelledHE.Lib.Reductions

end
