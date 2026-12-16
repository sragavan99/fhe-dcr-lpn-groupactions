module

public import LevelledHE.Lib.Params.Estimates

/-! The field-dependent read half-width and the dictionary budget in setup test (7). -/

@[expose] public section

namespace LevelledHE.Lib.Params

open Real Filter Asymptotics Sanity.Params

variable {εD δ εL : ℝ} {α θ δ' : ℚ}

private theorem sqrt_weight_le {A B x y w c s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : 0 < x) (hy : 0 ≤ y) (hw : w ≤ A * x ^ s) (hc : c ≤ B * y)
    (hc₀ : 0 ≤ c) :
    Real.sqrt (7 / 20 * w * c) ≤ Real.sqrt (7 / 20 * A * B) * (x ^ (s / 2) * y ^ ((1 : ℝ) / 2)) := by
  have hxpow := Real.rpow_nonneg hx.le s
  have hconst : 0 ≤ 7 / 20 * A * B := by positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hp : (x ^ (s / 2)) ^ 2 = x ^ s := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le, div_mul_cancel₀ _ (by norm_num)]
  have hq : (y ^ ((1 : ℝ) / 2)) ^ 2 = y := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hy]
  rw [mul_pow (Real.sqrt _), Real.sq_sqrt hconst, mul_pow (x ^ (s / 2)), hp, hq]
  calc
    7 / 20 * w * c ≤ (7 / 20 * (A * x ^ s)) * (B * y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hc hc₀ (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem eventually_field_degree_bounds (hpc : Statements.lem_prime_counts)
    (h : IsTemplate εD δ εL α θ δ') :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ lam in atTop, ∀ r ∈ (params α θ δ' lam).Rlist,
      let bound := D * parameterScale lam ^ (weightExponent α δ' / 2) *
        logParameterScale lam ^ ((3 : ℝ) / 2)
      ((params α θ δ' lam).W r : ℝ) ≤ bound ∧
      ((params α θ δ' lam).g r : ℝ) ≤ bound := by
  obtain ⟨_, A, _, hw⟩ := eventually_weight_cap_bounds hpc h
  obtain ⟨B, hB, hXi⟩ := eventually_clog_Xi_bound hpc h.one_le_theta α δ'
  obtain ⟨C, hC, hR⟩ := eventually_parameter_prime_bounds hpc h.one_le_theta α δ'
  let A' := max 1 A
  have hA' : 0 ≤ A' := zero_le_one.trans (le_max_left _ _)
  let S := Real.sqrt (7 / 20 * A' * B)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  let D := C * (S + 2)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hC (by linarith)
  refine ⟨4 * D, by linarith only [hD], ?_⟩
  filter_upwards [hw, hXi, hR, tendsto_logParameterScale.eventually_ge_atTop 1] with lam hw hXi hR hy
  intro r hr
  let p := params α θ δ' lam
  let x := parameterScale lam
  let y := logParameterScale lam
  let s := weightExponent α δ'
  let z := x ^ (s / 2)
  have hx : 0 < x := parameterScale_pos lam
  have hy₀ : 0 ≤ y := zero_le_one.trans hy
  have hs : 0 ≤ s := zero_le_one.trans (weightExponent_bounds h).1.le
  have hz : 1 ≤ z := Real.one_le_rpow (one_le_parameterScale lam) (div_nonneg hs (by norm_num))
  let q := y ^ ((1 : ℝ) / 2)
  have hq : 1 ≤ q := Real.one_le_rpow hy (by norm_num)
  have hzq : 1 ≤ z * q := one_le_mul_of_one_le_of_one_le hz hq
  have hw' : (p.w r : ℝ) ≤ A' * x ^ s := (hw r hr).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le _))
  let M : ℝ := 7 / 20 * (p.w r : ℝ) * (Nat.clog 2 p.Xi : ℝ)
  have hsqrt : Real.sqrt M ≤ S * (z * q) :=
    sqrt_weight_le hA' (zero_le_one.trans hB) hx hy₀ hw' hXi (Nat.cast_nonneg _)
  have hceil : (⌈Real.sqrt M⌉₊ : ℝ) ≤ (S + 1) * (z * q) := by
    rw [add_mul, one_mul]
    exact (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (add_le_add hsqrt hzq)
  have hs' : 1 + (⌈Real.sqrt M⌉₊ : ℝ) ≤ (S + 2) * (z * q) := by
    rw [show S + 2 = 1 + (S + 1) by ring, add_mul, one_mul]
    exact add_le_add hzq hceil
  have hW : (p.W r : ℝ) ≤ D * z * y ^ ((3 : ℝ) / 2) := by
    rw [show p.W r = (r - 1) / 2 + r * ⌈Real.sqrt M⌉₊ from W_eq α θ δ' lam r,
      Nat.cast_add, Nat.cast_mul]
    have hrad : (((r - 1) / 2 : ℕ) : ℝ) ≤ r :=
      (Nat.cast_le (α := ℝ)).2 ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    have hyq : y * q = y ^ ((3 : ℝ) / 2) := by
      have hypos : 0 < y := zero_lt_one.trans_le hy
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hypos, Real.rpow_one]
    calc
      _ ≤ (r : ℝ) + r * ⌈Real.sqrt M⌉₊ := add_le_add hrad le_rfl
      _ = (r : ℝ) * (1 + (⌈Real.sqrt M⌉₊ : ℝ)) := by ring
      _ ≤ (C * y) * ((S + 2) * (z * q)) := mul_le_mul (hR.2 r hr) hs'
        (by positivity) (mul_nonneg (zero_le_one.trans hC) hy₀)
      _ = D * z * y ^ ((3 : ℝ) / 2) := by rw [← hyq]; dsimp only [D]; ring
  have hg : (p.g r : ℝ) ≤ 4 * (p.W r : ℝ) := by
    have hNg : p.g r ≤ 4 * p.W r := min_le_left _ _
    exact_mod_cast hNg
  have hbound : (p.W r : ℝ) ≤ (4 * D) * z * y ^ ((3 : ℝ) / 2) := by
    have hpos : 0 ≤ D * z * y ^ ((3 : ℝ) / 2) :=
      mul_nonneg (mul_nonneg (zero_le_one.trans hD) (zero_le_one.trans hz)) (Real.rpow_nonneg hy₀ _)
    linarith only [hW, hpos]
  exact ⟨hbound, hg.trans (by linarith only [hW])⟩

private theorem clog_field_budget (p : SchemeParams) (r : ℕ) (hr : r ∈ p.toTransitionParams.R)
    (hg : 0 < p.g r) :
    Nat.clog 2 ((3 * p.d r * (r - 1)) ⌈/⌉ p.g r) ≤
      Nat.clog 2 (numVars p.toTransitionParams + 1) + 2 := by
  have hV : p.d r * (r - 1) ≤ numVars p.toTransitionParams := by
    rw [numVars_eq]
    exact Finset.single_le_sum (f := fun q => p.toTransitionParams.d q * (q - 1))
      (fun _ _ => Nat.zero_le _) hr
  have hceil : (3 * p.d r * (r - 1)) ⌈/⌉ p.g r ≤ 3 * p.d r * (r - 1) :=
    (ceilDiv_le_iff_le_mul hg).mpr (Nat.le_mul_of_pos_left _ hg)
  have hbound : 3 * p.d r * (r - 1) ≤ 4 * (numVars p.toTransitionParams + 1) := by
    rw [mul_assoc]
    omega
  exact (Nat.clog_mono_right _ (hceil.trans hbound)).trans
    ((clog_mul_le _ _).trans (by
      rw [show Nat.clog 2 4 = 2 from by decide, Nat.add_comm]))

set_option maxHeartbeats 800000 in
theorem eventually_dictionary_budget (hpc : Statements.lem_prime_counts)
    (h : IsTemplate εD δ εL α θ δ') :
    ∀ᶠ lam in atTop, (params α θ δ' lam).dictionaryLogBound ≤ logLam lam := by
  obtain ⟨D, hD, hd⟩ := eventually_field_degree_bounds hpc h
  obtain ⟨B, hB, hV⟩ := eventually_clog_numVars_bound hpc h
  obtain ⟨C, hC, hR⟩ := eventually_parameter_prime_bounds hpc h.one_le_theta α δ'
  let s := weightExponent α δ' / 2
  have hs : 0 < 1 - s := by have hb := (weightExponent_bounds h).2; dsimp [s]; linarith only [hb]
  filter_upwards [hd, hV, hR, tendsto_logParameterScale.eventually_ge_atTop 1,
    eventually_mul_logParameterScale_pow_lt_rpow hs (C * D * (B + 2)) 4] with lam hd hV hR hy ho
  let p := params α θ δ' lam
  let tp := p.toTransitionParams
  let x := parameterScale lam
  let y := logParameterScale lam
  have hx := parameterScale_pos lam
  have hxpow := Real.rpow_nonneg hx.le s
  have hy₀ : 0 ≤ y := zero_le_one.trans hy
  have hcard : (tp.R.card : ℝ) ≤ C * y :=
    (by exact_mod_cast List.toFinset_card_le p.Rlist : (tp.R.card : ℝ) ≤ p.Rlist.length).trans hR.1
  have hterm (r : ℕ) (hr : r ∈ tp.R) :
      ((p.g r * Nat.clog 2 ((3 * p.d r * (r - 1)) ⌈/⌉ p.g r) : ℕ) : ℝ) ≤
        (D * x ^ s * y ^ 2) * ((B + 2) * y) := by
    have hr' : r ∈ p.Rlist := List.mem_toFinset.mp hr
    by_cases hg : 0 < p.g r
    · have hlog : (Nat.clog 2 ((3 * p.d r * (r - 1)) ⌈/⌉ p.g r) : ℝ) ≤ (B + 2) * y := by
        have h₁ : (Nat.clog 2 ((3 * p.d r * (r - 1)) ⌈/⌉ p.g r) : ℝ) ≤
            (Nat.clog 2 (numVars tp + 1) : ℝ) + 2 := by exact_mod_cast clog_field_budget p r hr hg
        change (Nat.clog 2 (numVars tp + 1) : ℝ) ≤ B * y at hV
        linarith only [h₁, hV, hy]
      have hG : (p.g r : ℝ) ≤ D * x ^ s * y ^ 2 := (hd r hr').2.trans (by
        rw [← Real.rpow_two]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy (by norm_num))
          (mul_nonneg (zero_le_one.trans hD) hxpow))
      rw [Nat.cast_mul]
      exact mul_le_mul hG hlog (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (zero_le_one.trans hD) hxpow) (sq_nonneg y))
    · have hg' : p.g r = 0 := Nat.eq_zero_of_not_pos hg
      rw [hg', zero_mul, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hD) hxpow) (sq_nonneg y))
        (mul_nonneg (by linarith only [hB]) hy₀)
  apply (Nat.cast_le (α := ℝ)).mp
  change (p.dictionaryLogBound : ℝ) ≤ x
  rw [SchemeParams.dictionaryLogBound, Nat.cast_sum]
  calc
    _ ≤ ∑ _r ∈ tp.R, (D * x ^ s * y ^ 2) * ((B + 2) * y) := Finset.sum_le_sum hterm
    _ = (tp.R.card : ℝ) * ((D * x ^ s * y ^ 2) * ((B + 2) * y)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * y) * ((D * x ^ s * y ^ 2) * ((B + 2) * y)) := mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hD) hxpow) (sq_nonneg y))
        (mul_nonneg (by linarith only [hB]) hy₀))
    _ = x ^ s * (C * D * (B + 2) * y ^ 4) := by ring
    _ ≤ x ^ s * x ^ (1 - s) := mul_le_mul_of_nonneg_left ho.le hxpow
    _ = x := by rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]

end LevelledHE.Lib.Params

end
