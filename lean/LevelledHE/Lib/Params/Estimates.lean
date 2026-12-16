module

public import LevelledHE.Lib.Params.Noise

/-! The indicator count and the logarithmic bounds on the gate and sampling parameters.
Adapted from the first version's `LevelledHE.Lib.Params.Estimates`. -/

@[expose] public section

namespace LevelledHE.Lib.Params

open Real Filter Asymptotics Sanity.Params

variable {εD δ εL : ℝ} {α θ δ' : ℚ}

theorem eventually_numVars_bound (hpc : Statements.lem_prime_counts) (h : IsTemplate εD δ εL α θ δ') :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ lam in atTop,
      (numVars (params α θ δ' lam).toTransitionParams : ℝ) ≤ B * (parameterScale lam ^ (α : ℝ) * logParameterScale lam ^ 2) := by
  have hα := zero_lt_one.trans_le (template_one_le_alpha h)
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  obtain ⟨A, hA, hn⟩ := eventually_parameter_dimension_bounds hpc h.one_le_theta hα δ'
  obtain ⟨C, hC, hR⟩ := eventually_parameter_prime_bounds hpc h.one_le_theta α δ'
  let D := 4 * A + 1
  have hD : 1 ≤ D := by dsimp [D]; linarith only [hA]
  refine ⟨D * C ^ 2, one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hC), ?_⟩
  filter_upwards [hn, hR, tendsto_parameterScale.eventually_ge_atTop 1,
    tendsto_logParameterScale.eventually_ge_atTop 1] with lam hn hR hx hy
  let p := params α θ δ' lam
  let q := p.toTransitionParams
  let x := parameterScale lam ^ (α : ℝ)
  let y := logParameterScale lam
  have hx₁ : 1 ≤ x := Real.one_le_rpow hx hα'.le
  have hy₀ : 0 ≤ y := zero_le_one.trans hy
  have hCy : 0 ≤ C * y := mul_nonneg (zero_le_one.trans hC) hy₀
  have hDx : 0 ≤ D * x := mul_nonneg (zero_le_one.trans hD) (zero_le_one.trans hx₁)
  have hbound (r : ℕ) (hr : r ∈ q.R) : (q.d r * (r - 1) : ℕ) ≤ (D * x) * (C * y) := by
    have hr' : r ∈ p.Rlist := List.mem_toFinset.mp hr
    have hd : (q.d r : ℝ) ≤ D * x := by
      have hn' : (p.n r : ℝ) ≤ A * x := (hn r hr').2
      change ((4 * p.n r + 1 : ℕ) : ℝ) ≤ D * x
      push_cast
      change 4 * (p.n r : ℝ) + 1 ≤ (4 * A + 1) * x
      linarith only [hn', hx₁]
    have hrle : ((r - 1 : ℕ) : ℝ) ≤ C * y :=
      ((Nat.cast_le (α := ℝ)).2 (Nat.sub_le r 1)).trans (hR.2 r hr')
    rw [Nat.cast_mul]
    exact mul_le_mul hd hrle (Nat.cast_nonneg _) hDx
  have hcard : (q.R.card : ℝ) ≤ C * y :=
    ((Nat.cast_le (α := ℝ)).2 (List.toFinset_card_le p.Rlist)).trans hR.1
  change (numVars q : ℝ) ≤ (D * C ^ 2) * (x * y ^ 2)
  calc
    (numVars q : ℝ) = ∑ r ∈ q.R, ((q.d r * (r - 1) : ℕ) : ℝ) := by rw [numVars_eq, Nat.cast_sum]
    _ ≤ ∑ _r ∈ q.R, (D * x) * (C * y) := Finset.sum_le_sum hbound
    _ = (q.R.card : ℝ) * ((D * x) * (C * y)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * y) * ((D * x) * (C * y)) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hDx hCy)
    _ = _ := by ring

theorem numVars_isBigO (hpc : Statements.lem_prime_counts) (h : IsTemplate εD δ εL α θ δ') :
    (fun lam => (numVars (params α θ δ' lam).toTransitionParams : ℝ)) =O[atTop]
      fun lam => parameterScale lam ^ (α : ℝ) * logParameterScale lam ^ 2 := by
  obtain ⟨B, hB, hV⟩ := eventually_numVars_bound hpc h
  exact isBigO_of_eventually_le_mul (zero_le_one.trans hB) (hV.mono fun _ hV => ⟨Nat.cast_nonneg _, hV⟩)

theorem eventually_clog_numVars_bound (hpc : Statements.lem_prime_counts)
    (h : IsTemplate εD δ εL α θ δ') :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ lam in atTop,
      (Nat.clog 2 (numVars (params α θ δ' lam).toTransitionParams + 1) : ℝ) ≤ C * logParameterScale lam := by
  have hα : (1 : ℝ) ≤ α := by exact_mod_cast template_one_le_alpha h
  have hs : (0 : ℝ) ≤ (α : ℝ) + 2 := by linarith only [hα]
  obtain ⟨B, hB, hV⟩ := eventually_numVars_bound hpc h
  let C := Real.logb 2 (B + 1) + ((α : ℝ) + 2)
  have hB' : 1 ≤ B + 1 := by linarith only [hB]
  have hC : 0 ≤ C := by linarith only [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hB', hs]
  refine ⟨C + 1, by linarith only [hC], ?_⟩
  filter_upwards [hV, eventually_mul_logParameterScale_pow_lt_rpow (by norm_num : (0 : ℝ) < 1) 1 1,
    tendsto_parameterScale.eventually_ge_atTop 1, tendsto_logParameterScale.eventually_ge_atTop 1] with lam hV hxy hx hy
  rw [one_mul, pow_one, Real.rpow_one] at hxy
  let V := numVars (params α θ δ' lam).toTransitionParams
  have hx₀ : 0 < parameterScale lam := zero_lt_one.trans_le hx
  have hpower := (Real.rpow_add hx₀ (α : ℝ) 2).trans (congrArg _ (Real.rpow_two _))
  have hV' : (V : ℝ) ≤ B * parameterScale lam ^ ((α : ℝ) + 2) := by
    rw [hpower]
    exact hV.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hy) hxy.le 2)
        (Real.rpow_nonneg hx₀.le _)) (zero_le_one.trans hB))
  have hV₁ : ((V + 1 : ℕ) : ℝ) ≤ (B + 1) * parameterScale lam ^ ((α : ℝ) + 2) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add hV' (Real.one_le_rpow hx hs)
  have hlog := logb_le_mul_logb_of_le_mul_rpow hy hx₀ hB' (by positivity) hV₁
  have hclog := clog_le_logb_add_one (n := V + 1) (Nat.le_add_left 1 V)
  change (Nat.clog 2 (V + 1) : ℝ) ≤ (C + 1) * logParameterScale lam
  rw [add_mul, one_mul]
  exact hclog.trans (add_le_add hlog hy)

theorem clog_pow_le (n k : ℕ) : Nat.clog 2 (n ^ k) ≤ k * Nat.clog 2 n := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm k, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

theorem clog_Kstar_le (α θ δ' : ℚ) (lam : ℕ) :
    Nat.clog 2 (params α θ δ' lam).Kstar ≤ 4 * Nat.clog 2 (64 * ((params α θ δ' lam).t + 1)) := by
  let t := (params α θ δ' lam).t
  rw [Kstar_eq]
  have hsq : t ^ 2 ≤ (t + 1) ^ 4 :=
    (Nat.pow_le_pow_left (Nat.le_succ t) 2).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
  have hpow : 2 ^ 14 * t ^ 2 ≤ (64 * (t + 1)) ^ 4 := by
    rw [mul_pow]
    omega
  exact (Nat.clog_mono_right 2 hpow).trans (clog_pow_le _ _)

theorem clog_B0_add_one_le (α θ δ' : ℚ) (lam : ℕ) :
    Nat.clog 2 (B0 (params α θ δ' lam).toTransitionParams + 1) ≤
      4 * Nat.clog 2 (64 * ((params α θ δ' lam).t + 1)) := by
  let t := (params α θ δ' lam).t
  change Nat.clog 2 (16 * ((params α θ δ' lam).Kstar + 4) + 1) ≤ 4 * Nat.clog 2 (64 * (t + 1))
  rw [Kstar_eq]
  have hsq : t ^ 2 ≤ (t + 1) ^ 4 :=
    (Nat.pow_le_pow_left (Nat.le_succ t) 2).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
  have hfour : 1 ≤ (t + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos t)
  have hpow : 16 * (2 ^ 14 * t ^ 2 + 4) + 1 ≤ (64 * (t + 1)) ^ 4 := by
    rw [mul_pow]
    omega
  exact (Nat.clog_mono_right 2 hpow).trans (clog_pow_le _ _)

theorem clog_H_le (α θ δ' : ℚ) (lam : ℕ) :
    Nat.clog 2 (params α θ δ' lam).H ≤ 48 * Nat.clog 2 (64 * ((params α θ δ' lam).t + 1)) := by
  let p := params α θ δ' lam
  let t := p.t
  let z := 64 * (t + 1)
  let G := Nat.clog 2 z
  have hz : 64 ≤ z := by dsimp [z]; omega
  have hG : 1 ≤ G := Nat.clog_pos (by decide) (by omega)
  have hGz : G ≤ z := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le
  have ht : t ≤ z := by dsimp [z]; omega
  have hΛ : 16 * t ^ 2 + 1 ≤ z ^ 2 := by
    dsimp [z]
    have ht₂ : t ^ 2 ≤ (t + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ t) _
    have hone : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos t)
    rw [mul_pow]
    omega
  have hΓ : p.Gamma ≤ z ^ 4 := calc
    p.Gamma = 9 * G ^ 3 + 1 := Gamma_eq α θ δ' lam
    _ ≤ 9 * z ^ 3 + 1 := Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hGz _)) _
    _ ≤ 10 * z ^ 3 := by
      have h : 1 ≤ z ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    _ ≤ z ^ 4 := by
      rw [show z ^ 4 = z * z ^ 3 from pow_succ' z 3]
      exact Nat.mul_le_mul_right (z ^ 3) (by omega)
  have hlog₁ : Nat.clog 2 1201 ≤ 11 := by decide
  have hlog₂ : Nat.clog 2 t ≤ G := Nat.clog_mono_right _ ht
  have hlog₃ : Nat.clog 2 ((16 * t ^ 2 + 1) ^ 3) ≤ 3 * (2 * G) :=
    (clog_pow_le _ _).trans (Nat.mul_le_mul_left _ ((Nat.clog_mono_right _ hΛ).trans (clog_pow_le _ _)))
  have hlog₄ : Nat.clog 2 p.Gamma ≤ 4 * G := (Nat.clog_mono_right _ hΓ).trans (clog_pow_le _ _)
  have h₁ := clog_mul_le 1201 t
  have h₂ := clog_mul_le (1201 * t) ((16 * t ^ 2 + 1) ^ 3)
  have h₃ := clog_mul_le (1201 * t * (16 * t ^ 2 + 1) ^ 3) p.Gamma
  change Nat.clog 2 p.H ≤ 48 * G
  rw [show p.H = 1201 * t * (16 * t ^ 2 + 1) ^ 3 * p.Gamma from H_eq α θ δ' lam]
  omega

theorem eventually_clog_gate_base_bound (hθ : 1 ≤ θ) (α δ' : ℚ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ lam in atTop,
      (Nat.clog 2 (64 * ((params α θ δ' lam).t + 1)) : ℝ) ≤ C * logParameterScale lam := by
  have hθ' : (1 : ℝ) ≤ θ := by exact_mod_cast hθ
  have hθ₀ := zero_le_one.trans hθ'
  let C := Real.logb 2 192 + (θ : ℝ)
  have hC : 0 ≤ C := add_nonneg (Real.logb_nonneg (by norm_num) (by norm_num)) hθ₀
  refine ⟨C + 1, by linarith only [hC], ?_⟩
  filter_upwards [tendsto_logParameterScale.eventually_ge_atTop 1] with lam hy
  let t := (params α θ δ' lam).t
  let x := parameterScale lam
  have hpos : 1 ≤ 64 * (t + 1) := by omega
  have hx₀ : 0 < x := parameterScale_pos lam
  have ht := (t_bounds_parameterScale (zero_le_one.trans hθ) α δ' lam).2
  have ht' : ((64 * (t + 1) : ℕ) : ℝ) ≤ 192 * x ^ (θ : ℝ) := by
    push_cast
    change 64 * ((t : ℝ) + 1) ≤ _
    linarith only [ht, Real.one_le_rpow (one_le_parameterScale lam) hθ₀]
  have hlog := logb_le_mul_logb_of_le_mul_rpow hy hx₀ (by norm_num : (1 : ℝ) ≤ 192)
    ((Nat.cast_pos (α := ℝ)).2 (Nat.zero_lt_of_lt hpos)) ht'
  change (Nat.clog 2 (64 * (t + 1)) : ℝ) ≤ (C + 1) * logParameterScale lam
  rw [add_mul, one_mul]
  exact (clog_le_logb_add_one hpos).trans (add_le_add hlog hy)

theorem clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le

theorem clog_Xi_le (α θ δ' : ℚ) (lam : ℕ) :
    Nat.clog 2 (params α θ δ' lam).Xi ≤
      14 + 52 * Nat.clog 2 (64 * ((params α θ δ' lam).t + 1)) + (params α θ δ' lam).Rlist.length := by
  let p := params α θ δ' lam
  change Nat.clog 2 p.Xi ≤ 14 + 52 * Nat.clog 2 (64 * (p.t + 1)) + p.Rlist.length
  rw [show p.Xi = 2 ^ 14 * p.H * p.Kstar * p.Rlist.length from Xi_eq α θ δ' lam]
  have hlog2 : Nat.clog 2 (2 ^ 14) = 14 := Nat.clog_pow _ _ (by decide)
  have h₁ := clog_mul_le (2 ^ 14) p.H
  have h₂ := clog_mul_le (2 ^ 14 * p.H) p.Kstar
  have h₃ := clog_mul_le (2 ^ 14 * p.H * p.Kstar) p.Rlist.length
  have hH : Nat.clog 2 p.H ≤ 48 * Nat.clog 2 (64 * (p.t + 1)) := clog_H_le α θ δ' lam
  have hK : Nat.clog 2 p.Kstar ≤ 4 * Nat.clog 2 (64 * (p.t + 1)) := clog_Kstar_le α θ δ' lam
  have hR := clog_le_self p.Rlist.length
  omega

theorem eventually_clog_Xi_bound (hpc : Statements.lem_prime_counts) (hθ : 1 ≤ θ) (α δ' : ℚ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ lam in atTop,
      (Nat.clog 2 (params α θ δ' lam).Xi : ℝ) ≤ D * logParameterScale lam := by
  obtain ⟨C, hC, hc⟩ := eventually_clog_gate_base_bound hθ α δ'
  obtain ⟨B, hB, hb⟩ := eventually_parameter_prime_bounds hpc hθ α δ'
  refine ⟨14 + 52 * C + B, by linarith only [hC, hB], ?_⟩
  filter_upwards [hc, hb, tendsto_logParameterScale.eventually_ge_atTop 1] with lam hc hb hy
  have hXi : (Nat.clog 2 (params α θ δ' lam).Xi : ℝ) ≤
      14 + 52 * (Nat.clog 2 (64 * ((params α θ δ' lam).t + 1)) : ℝ) + (params α θ δ' lam).Rlist.length := by
    exact_mod_cast clog_Xi_le α θ δ' lam
  have h14 : (14 : ℝ) ≤ 14 * logParameterScale lam := by linarith only [hy]
  linarith only [hXi, hc, hb.1, h14]

theorem eventually_precision_coefficient_bound (hθ : 1 ≤ θ) (α δ' : ℚ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ lam in atTop, let p := params α θ δ' lam
      (((p.Gamma + 1) * Nat.clog 2 (B0 p.toTransitionParams + 1) : ℕ) : ℝ) ≤ B * logParameterScale lam ^ 4 := by
  obtain ⟨C, hC, hc⟩ := eventually_clog_gate_base_bound hθ α δ'
  let D := (9 : ℝ) * C ^ 3 + 2
  have hD : 1 ≤ D := by dsimp [D]; have := pow_nonneg (zero_le_one.trans hC) 3; linarith
  have hC' : 1 ≤ 4 * C := by linarith only [hC]
  refine ⟨D * (4 * C), one_le_mul_of_one_le_of_one_le hD hC', ?_⟩
  filter_upwards [hc, tendsto_logParameterScale.eventually_ge_atTop 1] with lam hc hy
  let p := params α θ δ' lam
  let G := (Nat.clog 2 (64 * (p.t + 1)) : ℝ)
  let y := logParameterScale lam
  have hG : G ≤ C * y := hc
  have hG0 : 0 ≤ G := Nat.cast_nonneg _
  have hB : (Nat.clog 2 (B0 p.toTransitionParams + 1) : ℝ) ≤ 4 * G := by
    change (Nat.clog 2 (B0 p.toTransitionParams + 1) : ℝ) ≤
      4 * (Nat.clog 2 (64 * (p.t + 1)) : ℝ)
    exact_mod_cast clog_B0_add_one_le α θ δ' lam
  have hΓ : ((p.Gamma + 1 : ℕ) : ℝ) ≤ D * y ^ 3 := by
    have he : p.Gamma + 1 = 9 * Nat.clog 2 (64 * (p.t + 1)) ^ 3 + 2 := by
      rw [show p.Gamma = 9 * Nat.clog 2 (64 * (p.t + 1)) ^ 3 + 1 from Gamma_eq α θ δ' lam]
    rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    change (9 : ℝ) * G ^ 3 + 2 ≤ D * y ^ 3
    calc
      _ ≤ (9 : ℝ) * (C * y) ^ 3 + 2 * y ^ 3 := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 hG 3) (by norm_num)) (by linarith only [one_le_pow₀ (n := 3) hy])
      _ = _ := by dsimp [D]; ring
  change (((p.Gamma + 1) * Nat.clog 2 (B0 p.toTransitionParams + 1) : ℕ) : ℝ) ≤ (D * (4 * C)) * y ^ 4
  rw [Nat.cast_mul]
  calc
    _ ≤ (D * y ^ 3) * (4 * (C * y)) := mul_le_mul hΓ
      (hB.trans (mul_le_mul_of_nonneg_left hG (by norm_num))) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

theorem recurrence_isBigO (hθ : 1 ≤ θ) (α δ' : ℚ) :
    (fun lam => ((((params α θ δ' lam).Gamma + 1) *
        Nat.clog 2 (B0 (params α θ δ' lam).toTransitionParams + 1) : ℕ) : ℝ)) =O[atTop]
      fun lam => logParameterScale lam ^ 4 := by
  obtain ⟨B, hB, hb⟩ := eventually_precision_coefficient_bound hθ α δ'
  exact isBigO_of_eventually_le_mul (zero_le_one.trans hB) (hb.mono fun _ h => ⟨Nat.cast_nonneg _, h⟩)

end LevelledHE.Lib.Params

end
