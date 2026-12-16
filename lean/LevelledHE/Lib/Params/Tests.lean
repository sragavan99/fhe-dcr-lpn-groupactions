module

public import LevelledHE.Lib.Params.Degree
public import LevelledHE.Statements.lem_admissible

/-! The eventual modulus, precision, and sampler cap inequalities. The modulus comparison
is adapted from the first version's `LevelledHE.Lib.Params.Tests`. -/

@[expose] public section

namespace LevelledHE.Lib.Params

open Real Filter

variable {εD δ εL : ℝ} {α θ δ' : ℚ}

theorem eventually_modulus_tests (hθ : 1 ≤ θ) (α δ' : ℚ) :
    ∀ᶠ lam in atTop, let p := params α θ δ' lam
      p.Kstar < 2 ^ (p.t - 1) ∧ (p.Kstar : ℝ) / (Nstar p.t : ℝ) ^ 2 < 1 / 8 ∧
      p.Kstar < Nstar p.t := by
  obtain ⟨C, _, hc⟩ := eventually_clog_gate_base_bound hθ α δ'
  filter_upwards [hc, tendsto_parameterScale.eventually_ge_atTop 4,
    tendsto_logParameterScale.eventually_ge_atTop 1,
    eventually_mul_logParameterScale_pow_lt_rpow (by norm_num : (0 : ℝ) < 1) (2 * (3 + 4 * C)) 1] with lam hc hx hy ho
  let p := params α θ δ' lam
  let G := Nat.clog 2 (64 * (p.t + 1))
  have ht : parameterScale lam ≤ (p.t : ℝ) := (Nat.cast_le (α := ℝ)).mpr (logLam_le_t hθ α δ' lam)
  have ht₁ : 1 ≤ p.t := (one_le_logLam lam).trans (logLam_le_t hθ α δ' lam)
  have hK : Nat.clog 2 p.Kstar ≤ 4 * G := clog_Kstar_le α θ δ' lam
  have hclog8 : Nat.clog 2 (8 * p.Kstar) ≤ 3 + 4 * G := by
    calc
      _ ≤ Nat.clog 2 8 + Nat.clog 2 p.Kstar := clog_mul_le _ _
      _ ≤ 3 + 4 * G := add_le_add (by decide) hK
  have hclog8' : (Nat.clog 2 (8 * p.Kstar) : ℝ) ≤ 3 + 4 * (G : ℝ) := by exact_mod_cast hclog8
  have hc' : (G : ℝ) ≤ C * logParameterScale lam := hc
  have h3 : (3 : ℝ) ≤ 3 * logParameterScale lam := by linarith only [hy]
  have hsmall : Nat.clog 2 (8 * p.Kstar) < p.t - 1 := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_sub ht₁, Nat.cast_one]
    rw [pow_one, Real.rpow_one] at ho
    linarith only [hclog8', hc', h3, ho, ht, hx]
  have hbound : 8 * p.Kstar < 2 ^ (p.t - 1) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hsmall)
  have hN : 2 ^ (p.t - 1) ≤ Nstar p.t := by
    unfold Nstar
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hN₁ : 1 ≤ Nstar p.t := Nat.one_le_two_pow
  have hN₂ : Nstar p.t ≤ Nstar p.t ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.zero_lt_of_lt hN₁) (by decide : 1 ≤ 2)
  have hK' : p.Kstar < 2 ^ (p.t - 1) := (show p.Kstar ≤ 8 * p.Kstar by omega).trans_lt hbound
  refine ⟨hK', ?_, hK'.trans_le hN⟩
  have hN₀ : (0 : ℝ) < Nstar p.t := (Nat.cast_pos (α := ℝ)).2 (Nat.zero_lt_of_lt hN₁)
  have hdiv : (8 : ℝ) * (p.Kstar : ℝ) < (Nstar p.t : ℝ) ^ 2 := by
    exact_mod_cast hbound.trans_le (hN.trans hN₂)
  exact (div_lt_iff₀ (pow_pos hN₀ 2)).2 (by linarith only [hdiv])

private theorem clog_precision_sum_le (ha : Statements.lem_admissible) (α θ δ' : ℚ) (lam : ℕ)
    (hb : (params α θ δ' lam).dictionaryLogBound ≤ logLam lam) :
    let p := params α θ δ' lam
    Nat.clog 2 (numMonomials p.toTransitionParams + p.Kstar ^ 2 + 2) ≤
      logLam lam + 8 * Nat.clog 2 (64 * (p.t + 1)) + 3 := by
  dsimp only
  let p := params α θ δ' lam
  let J := numMonomials p.toTransitionParams
  let G := Nat.clog 2 (64 * (p.t + 1))
  have hJ : J ≤ 2 ^ logLam lam := (ha α θ δ' lam).1.trans
    (Nat.pow_le_pow_right (by decide) hb)
  have hJlo : Nat.clog 2 J ≤ logLam lam := Nat.clog_le_of_le_pow hJ
  have hK : Nat.clog 2 p.Kstar ≤ 4 * G := clog_Kstar_le α θ δ' lam
  have hKsq := clog_pow_le p.Kstar 2
  have h2 : Nat.clog 2 2 = 1 := by decide
  have hK' : Nat.clog 2 (p.Kstar ^ 2 + 2) ≤ 8 * G + 2 := by
    have h := clog_add_le_max_add_one (p.Kstar ^ 2) 2
    omega
  change Nat.clog 2 (J + p.Kstar ^ 2 + 2) ≤ logLam lam + 8 * G + 3
  rw [Nat.add_assoc]
  have h := clog_add_le_max_add_one J (p.Kstar ^ 2 + 2)
  omega

/-- The precision test follows from the dictionary budget and the logarithmic gate estimate. -/
theorem eventually_precision_test (ha : Statements.lem_admissible) (hpc : Statements.lem_prime_counts)
    (h : IsTemplate εD δ εL α θ δ') :
    ∀ᶠ lam in atTop, let p := params α θ δ' lam
      (p.Gamma + 1) * Nat.clog 2 (B0 p.toTransitionParams + 1) +
        Nat.clog 2 (numMonomials p.toTransitionParams + p.Kstar ^ 2 + 2) + 6 ≤ 2 * p.t - 2 := by
  obtain ⟨C, hC, hc⟩ := eventually_clog_gate_base_bound h.one_le_theta α δ'
  obtain ⟨B, _, hb⟩ := eventually_precision_coefficient_bound h.one_le_theta α δ'
  filter_upwards [hc, hb, eventually_dictionary_budget hpc h,
    eventually_mul_logParameterScale_pow_lt_rpow (by norm_num : (0 : ℝ) < 1) (2 * (B + 8 * C + 11)) 4,
    tendsto_logParameterScale.eventually_ge_atTop 1, tendsto_parameterScale.eventually_ge_atTop 4] with
    lam hc hb hbudget ho hy hx
  let p := params α θ δ' lam
  let G := Nat.clog 2 (64 * (p.t + 1))
  let U := (p.Gamma + 1) * Nat.clog 2 (B0 p.toTransitionParams + 1)
  let V := Nat.clog 2 (numMonomials p.toTransitionParams + p.Kstar ^ 2 + 2)
  let x := parameterScale lam
  let y := logParameterScale lam
  have ht : x ≤ (p.t : ℝ) := (Nat.cast_le (α := ℝ)).mpr (logLam_le_t h.one_le_theta α δ' lam)
  have hV : (V : ℝ) ≤ x + 8 * (G : ℝ) + 3 := by
    have hN := (Nat.cast_le (α := ℝ)).mpr (clog_precision_sum_le ha α θ δ' lam hbudget)
    simpa only [x, parameterScale, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hN
  have hG : (G : ℝ) ≤ C * y := hc
  have hU : (U : ℝ) ≤ B * y ^ 4 := hb
  have hy₁ : y ≤ y ^ (4 : ℕ) := by simpa only [pow_one] using pow_le_pow_right₀ hy (by decide : 1 ≤ 4)
  have hy₄ : 1 ≤ y ^ (4 : ℕ) := hy.trans hy₁
  have hrest : (U : ℝ) + 8 * (G : ℝ) + 11 ≤ (B + 8 * C + 11) * y ^ 4 := by
    have hCy := mul_le_mul_of_nonneg_left hy₁ (zero_le_one.trans hC)
    have h11 := mul_le_mul_of_nonneg_left hy₄ (by norm_num : (0 : ℝ) ≤ 11)
    linarith only [hU, hG, hCy, h11]
  rw [Real.rpow_one] at ho
  have hprec : U + V + 6 + 2 ≤ 2 * p.t := by
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [ht, hV, hrest, ho, hx]
  change U + V + 6 ≤ 2 * p.t - 2
  omega

private theorem clog_sampler_numerator_le (α θ δ' : ℚ) (lam : ℕ) :
    let p := params α θ δ' lam
    let V := numVars p.toTransitionParams
    Nat.clog 2 (4096 * (3 * p.H * p.Kstar * V)) ≤
      14 + 52 * Nat.clog 2 (64 * (p.t + 1)) + Nat.clog 2 (V + 1) := by
  dsimp only
  let p := params α θ δ' lam
  let V := numVars p.toTransitionParams
  let G := Nat.clog 2 (64 * (p.t + 1))
  change Nat.clog 2 (4096 * (3 * p.H * p.Kstar * V)) ≤
    14 + 52 * G + Nat.clog 2 (V + 1)
  have h₁ := clog_mul_le 3 p.H
  have h₂ := clog_mul_le (3 * p.H) p.Kstar
  have h₃ := clog_mul_le (3 * p.H * p.Kstar) V
  have h₄ := clog_mul_le 4096 (3 * p.H * p.Kstar * V)
  have h12 : Nat.clog 2 4096 = 12 := by decide
  have h2 : Nat.clog 2 3 = 2 := by decide
  have hH : Nat.clog 2 p.H ≤ 48 * G := clog_H_le α θ δ' lam
  have hK : Nat.clog 2 p.Kstar ≤ 4 * G := clog_Kstar_le α θ δ' lam
  have hV : Nat.clog 2 V ≤ Nat.clog 2 (V + 1) := Nat.clog_mono_right 2 (Nat.le_succ V)
  omega

/-- The cap on the cumulative sampling error in setup test (10). -/
theorem eventually_sampler_caps_test (hpc : Statements.lem_prime_counts) (h : IsTemplate εD δ εL α θ δ') :
    ∀ᶠ lam in atTop, let p := params α θ δ' lam
      (3 * p.H * p.Kstar * numVars p.toTransitionParams : ℝ) / 2 ^ (p.t ^ 2) < 1 / 4096 := by
  obtain ⟨A, _, ha⟩ := eventually_clog_gate_base_bound h.one_le_theta α δ'
  obtain ⟨B, _, hb⟩ := eventually_clog_numVars_bound hpc h
  filter_upwards [ha, hb, tendsto_logParameterScale.eventually_ge_atTop 1,
    eventually_mul_logParameterScale_pow_lt_rpow (by norm_num : (0 : ℝ) < 1) (14 + 52 * A + B) 1] with lam ha hb hy ho
  let p := params α θ δ' lam
  let V := numVars p.toTransitionParams
  let G := Nat.clog 2 (64 * (p.t + 1))
  let M := 4096 * (3 * p.H * p.Kstar * V)
  have hA : (G : ℝ) ≤ A * logParameterScale lam := ha
  have hB : (Nat.clog 2 (V + 1) : ℝ) ≤ B * logParameterScale lam := hb
  have ht : parameterScale lam ≤ (p.t : ℝ) := (Nat.cast_le (α := ℝ)).mpr (logLam_le_t h.one_le_theta α δ' lam)
  have ht₁ : 1 ≤ p.t := (one_le_logLam lam).trans (logLam_le_t h.one_le_theta α δ' lam)
  have hM : (Nat.clog 2 M : ℝ) ≤ 14 + 52 * (G : ℝ) + (Nat.clog 2 (V + 1) : ℝ) := by
    exact_mod_cast clog_sampler_numerator_le α θ δ' lam
  have h14 : (14 : ℝ) ≤ 14 * logParameterScale lam := by linarith only [hy]
  have hs : Nat.clog 2 M < p.t := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [pow_one, Real.rpow_one] at ho
    linarith only [hM, hA, hB, h14, ht, ho]
  have ht_sq : p.t ≤ p.t ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.zero_lt_of_lt ht₁) (by decide : 1 ≤ 2)
  have hMn : M < 2 ^ (p.t ^ 2) := (Nat.le_pow_clog (by decide : 1 < 2) _).trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (hs.trans_le ht_sq))
  have hMr : (4096 : ℝ) * (3 * (p.H : ℝ) * (p.Kstar : ℝ) * (V : ℝ)) <
      2 ^ (p.t ^ 2) := by exact_mod_cast hMn
  change (3 * (p.H : ℝ) * (p.Kstar : ℝ) * (V : ℝ)) / 2 ^ (p.t ^ 2) < 1 / 4096
  exact (div_lt_iff₀ (by positivity)).2 (by linarith only [hMr])

end LevelledHE.Lib.Params

end
