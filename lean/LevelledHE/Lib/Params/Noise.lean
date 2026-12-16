module

public import LevelledHE.Lib.Params.AsymptoticScale
import LevelledHE.Lib.Reductions.Prefix

/-! Uniform bounds on the dyadic noise rates and the mask weight cap. -/

@[expose] public section

namespace LevelledHE.Lib.Params

open Real Filter Asymptotics Sanity.Params

variable {εD δ εL : ℝ} {α θ δ' : ℚ}

theorem template_one_le_alpha (h : IsTemplate εD δ εL α θ δ') : 1 ≤ α :=
  h.one_le_theta.trans h.theta_le_alpha

theorem template_one_lt_alpha (h : IsTemplate εD δ εL α θ δ') : 1 < α := by
  have hα₁ : (1 : ℝ) ≤ α := by exact_mod_cast template_one_le_alpha h
  have hδ := (IsTemplate.standing h).1
  have hlo := h.one_lt_alpha_mul.trans_le (mul_le_of_le_one_right (zero_le_one.trans hα₁) (by linarith only [hδ]))
  exact_mod_cast hlo

theorem template_delta'_bounds (h : IsTemplate εD δ εL α θ δ') : (0 : ℝ) < δ' ∧ (δ' : ℝ) < 1 :=
  ⟨by exact_mod_cast h.delta'_pos, h.delta'_le_delta.trans_lt (IsTemplate.standing h).2.1⟩

/-- The exponent in the weight and degree estimates. -/
def weightExponent (α δ' : ℚ) : ℝ := (α : ℝ) * (1 - (δ' : ℝ))

theorem weightExponent_bounds (h : IsTemplate εD δ εL α θ δ') :
    1 < weightExponent α δ' ∧ weightExponent α δ' < 2 := by
  have hα : (1 : ℝ) ≤ α := by exact_mod_cast template_one_le_alpha h
  have hlo := h.one_lt_alpha_mul.trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h.delta'_le_delta 1) (zero_le_one.trans hα))
  refine ⟨hlo, ?_⟩
  change (α : ℝ) * (1 - (δ' : ℝ)) < 2
  exact_mod_cast h.alpha_mul_lt_two

theorem log_dimension_ge {lam r : ℕ} (hx : 0 < parameterScale lam)
    (hn : parameterScale lam ^ (α : ℝ) ≤ ((params α θ δ' lam).n r : ℝ)) :
    (α : ℝ) * logParameterScale lam ≤ Real.logb 2 ((params α θ δ' lam).n r) := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos hx _) hn
  rwa [Real.logb_rpow_eq_mul_logb_of_pos hx] at h

private theorem three_le_parameter_prime {α θ δ' : ℚ} {lam r : ℕ}
    (hr : r ∈ (params α θ δ' lam).Rlist) : 3 ≤ r := by
  obtain ⟨hp, hn⟩ := Lib.Reductions.prime_and_ne_two_of_mem_Rlist hr
  have := hp.two_le
  omega

private theorem field_rate_bounds {α θ δ' : ℚ} {lam r : ℕ}
    (hr : r ∈ (params α θ δ' lam).Rlist) :
    let p := params α θ δ' lam
    (p.n r : ℝ) ^ (-(δ' : ℝ)) ≤ p.tau r ∧
      p.tau r < 3 * (p.n r : ℝ) ^ (-(δ' : ℝ)) := by
  let p := params α θ δ' lam
  have hr3 := three_le_parameter_prime hr
  have hr3R : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have hr1 : 1 < r := by omega
  have hden : 0 < (r : ℝ) - 1 := by linarith only [hr3R]
  have hrlo : 1 ≤ (r : ℝ) / ((r : ℝ) - 1) := (le_div_iff₀ hden).mpr (by linarith)
  have hrhi : (r : ℝ) / ((r : ℝ) - 1) ≤ 3 / 2 := (div_le_iff₀ hden).mpr
    (by linarith only [hr3R])
  obtain ⟨hlo, hhi⟩ := tau_bounds α θ δ' lam r hr1
  have hn : 0 ≤ (p.n r : ℝ) ^ (-(δ' : ℝ)) := by positivity
  constructor
  · exact (le_mul_of_one_le_left hn hrlo).trans hlo
  · refine hhi.trans_le ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hrhi]) hn

/-- The dyadic replacement rates eventually pass setup test (6). -/
theorem eventually_tau_lt_eighth (hpc : Statements.lem_prime_counts)
    (h : IsTemplate εD δ εL α θ δ') :
    ∀ᶠ lam in atTop, ∀ r ∈ (params α θ δ' lam).Rlist, (params α θ δ' lam).tau r < 1 / 8 := by
  have hα : (0 : ℚ) < α := zero_lt_one.trans_le (template_one_le_alpha h)
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hδ' := (template_delta'_bounds h).1
  obtain ⟨_, _, hn⟩ := eventually_parameter_dimension_bounds hpc h.one_le_theta hα δ'
  filter_upwards [hn, eventually_mul_logParameterScale_pow_lt_rpow (mul_pos hα' hδ') 24 0] with lam hn hsmall
  intro r hr
  let p := params α θ δ' lam
  let x := parameterScale lam
  have hx : 0 < x := parameterScale_pos lam
  have hnneg : (p.n r : ℝ) ^ (-(δ' : ℝ)) ≤ (x ^ ((α : ℝ) * (δ' : ℝ)))⁻¹ := by
    rw [← Real.rpow_neg hx.le, ← mul_neg, Real.rpow_mul hx.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx _) (hn r hr).1 (neg_nonpos.mpr hδ'.le)
  have hxpow : 0 < x ^ ((α : ℝ) * (δ' : ℝ)) := Real.rpow_pos_of_pos hx _
  simp only [pow_zero, mul_one] at hsmall
  calc
    p.tau r < 3 * (p.n r : ℝ) ^ (-(δ' : ℝ)) := (field_rate_bounds hr).2
    _ ≤ 3 / x ^ ((α : ℝ) * (δ' : ℝ)) := by rw [div_eq_mul_inv]; gcongr
    _ < 1 / 8 := (div_lt_iff₀ hxpow).mpr (by change 24 < x ^ _ at hsmall; linarith only [hsmall])

private theorem d_tau_bounds {α θ δ' : ℚ} {lam r : ℕ}
    (hr : r ∈ (params α θ δ' lam).Rlist) :
    let p := params α θ δ' lam
    4 * (p.n r : ℝ) ^ (1 - (δ' : ℝ)) ≤ (p.d r : ℝ) * p.tau r ∧
      (p.d r : ℝ) * p.tau r ≤ 15 * (p.n r : ℝ) ^ (1 - (δ' : ℝ)) := by
  dsimp only
  let p := params α θ δ' lam
  let n : ℝ := p.n r
  have hn : 1 ≤ n := Nat.one_le_cast.mpr (n_pos α θ δ' lam r)
  have hd : (p.d r : ℝ) = 4 * n + 1 := by rw [SchemeParams.d]; push_cast; rfl
  obtain ⟨hlo, hhi⟩ := field_rate_bounds hr
  have hprod : n ^ (1 - (δ' : ℝ)) = n * n ^ (-(δ' : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add (zero_lt_one.trans_le hn), Real.rpow_one]
  rw [show (p.d r : ℝ) = 4 * n + 1 from hd]
  change 4 * n ^ (1 - (δ' : ℝ)) ≤ (4 * n + 1) * p.tau r ∧
    (4 * n + 1) * p.tau r ≤ 15 * n ^ (1 - (δ' : ℝ))
  rw [hprod]
  constructor
  · calc
      _ = (4 * n) * n ^ (-(δ' : ℝ)) := by ring
      _ ≤ (4 * n + 1) * p.tau r := mul_le_mul (le_add_of_nonneg_right zero_le_one) hlo
        (by positivity) (by positivity)
  · calc
      (4 * n + 1) * p.tau r ≤ (5 * n) * (3 * n ^ (-(δ' : ℝ))) :=
        mul_le_mul (by linarith only [hn]) hhi.le (Lib.Reductions.params_tau_pos α θ δ' lam r).le
          (by positivity)
      _ = _ := by ring

theorem eventually_d_tau_bounds (hpc : Statements.lem_prime_counts)
    (h : IsTemplate εD δ εL α θ δ') :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ lam in atTop, ∀ r ∈ (params α θ δ' lam).Rlist,
      c * parameterScale lam ^ weightExponent α δ' ≤
        ((params α θ δ' lam).d r : ℝ) * (params α θ δ' lam).tau r ∧
      ((params α θ δ' lam).d r : ℝ) * (params α θ δ' lam).tau r ≤
        C * parameterScale lam ^ weightExponent α δ' := by
  have hα : (0 : ℚ) < α := zero_lt_one.trans_le (template_one_le_alpha h)
  have hδ' := (template_delta'_bounds h).2
  obtain ⟨A, hA, hn⟩ := eventually_parameter_dimension_bounds hpc h.one_le_theta hα δ'
  let s := 1 - (δ' : ℝ)
  have hs : 0 ≤ s := (sub_pos.mpr hδ').le
  refine ⟨4, 15 * A ^ s, by norm_num, ?_⟩
  filter_upwards [hn] with lam hn
  intro r hr
  let p := params α θ δ' lam
  let x := parameterScale lam
  have hx : 0 ≤ x := (parameterScale_pos lam).le
  have hxpow : 0 ≤ x ^ (α : ℝ) := Real.rpow_nonneg hx _
  have hnpow : x ^ weightExponent α δ' ≤ (p.n r : ℝ) ^ s ∧
      (p.n r : ℝ) ^ s ≤ A ^ s * x ^ weightExponent α δ' := by
    rw [weightExponent, Real.rpow_mul hx, ← show s = 1 - (δ' : ℝ) from rfl]
    exact ⟨Real.rpow_le_rpow hxpow (hn r hr).1 hs,
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (hn r hr).2 hs).trans_eq (Real.mul_rpow (zero_le_one.trans hA) hxpow)⟩
  obtain ⟨hlo, hhi⟩ := d_tau_bounds hr
  exact ⟨(mul_le_mul_of_nonneg_left hnpow.1 (by norm_num)).trans hlo,
    hhi.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnpow.2 (by norm_num))⟩

private theorem field_cap_bounds {α θ δ' : ℚ} {lam r : ℕ}
    (hr : r ∈ (params α θ δ' lam).Rlist) :
    let p := params α θ δ' lam
    (p.d r : ℝ) * p.tau r ≤ (p.w r : ℝ) ∧
      (p.w r : ℝ) ≤ 2 * (p.d r : ℝ) * p.tau r + 1 := by
  dsimp only
  let p := params α θ δ' lam
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast three_le_parameter_prime hr
  have hrpos : (0 : ℝ) < r := by linarith only [hr3]
  have hdivlo : 0 ≤ (1 : ℝ) / r := by positivity
  have hdivhi : (1 : ℝ) / r ≤ 1 / 2 :=
    (div_le_iff₀ hrpos).mpr (by linarith only [hr3])
  have hprod : 0 ≤ (p.d r : ℝ) * p.tau r :=
    mul_nonneg (Nat.cast_nonneg _) (Lib.Reductions.params_tau_pos α θ δ' lam r).le
  rw [show p.w r = _ from w_eq α θ δ' lam r]
  constructor
  · refine le_trans ?_ (Nat.le_ceil _)
    rw [show (2 * (p.d r : ℝ) * p.tau r * (1 - 1 / (r : ℝ))) =
        ((p.d r : ℝ) * p.tau r) * (2 * (1 - 1 / (r : ℝ))) by ring]
    exact le_mul_of_one_le_right hprod (by linarith only [hdivhi])
  · have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ 2 * (p.d r : ℝ) * p.tau r * (1 - 1 / (r : ℝ)) from by
        rw [mul_assoc 2]
        exact mul_nonneg (mul_nonneg (by norm_num) hprod) (by linarith only [hdivhi]))
    have hprod₂ : 0 ≤ 2 * (p.d r : ℝ) * p.tau r := by
      rw [mul_assoc 2]
      exact mul_nonneg (by norm_num) hprod
    have hmul := mul_le_of_le_one_right hprod₂ (show 1 - (1 : ℝ) / r ≤ 1 by linarith only [hdivlo])
    exact hceil.le.trans (add_le_add hmul le_rfl)

theorem eventually_weight_cap_bounds (hpc : Statements.lem_prime_counts)
    (h : IsTemplate εD δ εL α θ δ') :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ lam in atTop, ∀ r ∈ (params α θ δ' lam).Rlist,
      c * parameterScale lam ^ weightExponent α δ' ≤ ((params α θ δ' lam).w r : ℝ) ∧
      ((params α θ δ' lam).w r : ℝ) ≤ C * parameterScale lam ^ weightExponent α δ' := by
  obtain ⟨c, C, hc, hrate⟩ := eventually_d_tau_bounds hpc h
  refine ⟨c, 2 * C + 1, hc, ?_⟩
  filter_upwards [hrate] with lam hrate
  intro r hr
  have hx : 1 ≤ parameterScale lam ^ weightExponent α δ' :=
    Real.one_le_rpow (one_le_parameterScale lam) (zero_le_one.trans (weightExponent_bounds h).1.le)
  obtain ⟨hlo, hhi⟩ := field_cap_bounds hr
  exact ⟨(hrate r hr).1.trans hlo, hhi.trans (by nlinarith only [(hrate r hr).2, hx])⟩

end LevelledHE.Lib.Params

end
