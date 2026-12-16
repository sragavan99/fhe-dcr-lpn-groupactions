module

public import LevelledHE.Lib.GSetup.ParamScale
public import LevelledHE.Defs.G.DDH

@[expose] public section

namespace LevelledHE.Lib.GSetup

open G Filter Asymptotics

/-- The rounded security scale tends to infinity in its natural-number representation. -/
theorem params_v_tendsto : Tendsto (fun lam : ℕ => (G.params lam).v) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [Params.tendsto_parameterScale.eventually_ge_atTop (a : ℝ)] with lam h
  change (a : ℝ) ≤ ((G.params lam).v : ℝ) at h
  exact_mod_cast h

/-- The action bit length tends to infinity. -/
theorem params_b_tendsto : Tendsto (fun lam : ℕ => (G.params lam).b) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [params_v_tendsto.eventually_ge_atTop a] with lam h
  have hv : (G.params lam).v ≤ (G.params lam).v ^ 4 := Nat.le_self_pow (by decide) _
  exact h.trans (hv.trans ((Nat.le_add_right _ _).trans (params_b_fourth lam)))

/-- Every positive power of the bit length grows faster than the rounded security scale. -/
theorem params_b_rpow_div_v_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun lam : ℕ => ((G.params lam).b : ℝ) ^ c / (G.params lam).v) atTop atTop := by
  have hL := Params.tendsto_logParameterScale.eventually_ge_atTop ((2 / c) ^ 2)
  apply tendsto_atTop.mpr
  intro A
  filter_upwards [hL, Params.tendsto_parameterScale.eventually_ge_atTop A] with lam ht hA
  let p := G.params lam
  let v : ℝ := p.v
  let t := Real.logb 2 v
  have hv : 0 < v := Params.parameterScale_pos lam
  have hb : (0 : ℝ) < p.b := by
    exact_mod_cast (show 0 < p.b from lt_of_lt_of_le (by positivity) (params_b_fourth lam))
  have hb₈ : (0 : ℝ) < (p.b - 8 : ℕ) := by
    have hlo : p.v ^ 4 + 8 ≤ p.b := params_b_fourth lam
    have hpos : 0 < p.v ^ 4 := Nat.pow_pos (Params.one_le_logLam lam)
    exact_mod_cast (show 0 < p.b - 8 by omega)
  have ht₀ : 0 ≤ t := Real.logb_nonneg (by norm_num) (Params.one_le_parameterScale lam)
  have hlog : t ^ (3 / 2 : ℝ) ≤ Real.logb 2 p.b :=
    (params_log_b_lower lam).trans (Real.logb_le_logb_of_le (by norm_num) hb₈
      (by exact_mod_cast Nat.sub_le p.b 8))
  have hpow : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' ht₀ (by norm_num)]
    congr 1
    norm_num
  have hs : 2 / c ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by positivity) ht₀]
    exact ht
  have hc₂ : 2 ≤ c * Real.sqrt t := by
    have h := (div_le_iff₀ hc).mp hs
    linarith only [h]
  have hcompare : v ^ (2 : ℝ) ≤ (p.b : ℝ) ^ c := by
    apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos hv _) (Real.rpow_pos_of_pos hb _)).mp
    rw [Real.logb_rpow_eq_mul_logb_of_pos hv, Real.logb_rpow_eq_mul_logb_of_pos hb]
    change 2 * t ≤ c * Real.logb 2 p.b
    rw [hpow] at hlog
    calc
      2 * t ≤ (c * Real.sqrt t) * t := mul_le_mul_of_nonneg_right hc₂ ht₀
      _ = c * (t * Real.sqrt t) := by ring
      _ ≤ c * Real.logb 2 p.b := mul_le_mul_of_nonneg_left hlog hc.le
  change A ≤ v at hA
  exact hA.trans ((le_div_iff₀ hv).mpr (by simpa only [Real.rpow_two, pow_two] using hcompare))

private theorem polynomial_eval_eventually_le (h : Polynomial ℝ) :
    ∃ d : ℕ, ∀ᶠ lam : ℕ in atTop, h.eval (lam : ℝ) ≤ ((lam : ℝ) + 2) ^ d := by
  let d := h.natDegree
  let s := Finset.range (d + 1)
  let A := ∑ i ∈ s, |h.coeff i|
  refine ⟨d + 1, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop A] with lam hlam
  have hx : (0 : ℝ) ≤ lam := by positivity
  have hy : (1 : ℝ) ≤ (lam : ℝ) + 2 := by linarith only [hx]
  calc
    h.eval (lam : ℝ) = ∑ i ∈ s, h.coeff i * (lam : ℝ) ^ i := Polynomial.eval_eq_sum_range _
    _ ≤ A * ((lam : ℝ) + 2) ^ d := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hid : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hpow : (lam : ℝ) ^ i ≤ ((lam : ℝ) + 2) ^ d := by
        exact (pow_le_pow_left₀ hx (by linarith) _).trans (pow_le_pow_right₀ hy hid)
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
    _ ≤ ((lam : ℝ) + 2) ^ (d + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith only [hlam]) (by positivity)

private theorem params_poly_power_bound (h : Polynomial ℝ) :
    ∃ d : ℕ, ∀ᶠ lam : ℕ in atTop, h.eval (lam : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) * (G.params lam).v) := by
  obtain ⟨d, hd⟩ := polynomial_eval_eventually_le h
  refine ⟨d, hd.mono fun lam hlam => ?_⟩
  have hpow : ((lam : ℝ) + 2) ≤ (2 : ℝ) ^ (G.params lam).v := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (lam + 2)
  refine hlam.trans <| (pow_le_pow_left₀ (by positivity) hpow d).trans_eq ?_
  rw [← pow_mul, mul_comm, ← Real.rpow_natCast, Nat.cast_mul]

/-- Any fixed multiple of the rounded size is eventually dominated by a positive power of b. -/
theorem params_rpow_eventually_ge (c : ℝ) (hc : 0 < c) (A : ℝ) :
    ∀ᶠ lam : ℕ in atTop, A * (G.params lam).v ≤ ((G.params lam).b : ℝ) ^ c := by
  filter_upwards [(params_b_rpow_div_v_tendsto c hc).eventually_ge_atTop A] with lam h
  exact (le_div_iff₀ (Params.parameterScale_pos lam)).mp h

/-- The four positive-polynomial bounds of Lemma g-params(b). -/
theorem params_positive_polynomial (εA : ℝ) (hε : 0 < εA) (h : Polynomial ℝ)
    (hpos : ∀ lam : ℕ, 0 < h.eval (lam : ℝ)) :
    ∀ᶠ lam : ℕ in atTop,
      let b := (G.params lam).b
      h.eval (lam : ℝ) ≤ 2 ^ ddhExponent b εA ∧
        2 ^ (-ddhExponent b εA) ≤ 1 / h.eval (lam : ℝ) ∧
        setupError b ≤ 1 / h.eval (lam : ℝ) ∧ h.eval (lam : ℝ) * actionError b ≤ 1 / h.eval (lam : ℝ) := by
  obtain ⟨d, hd⟩ := params_poly_power_bound h
  filter_upwards [hd, params_rpow_eventually_ge εA hε d,
    params_rpow_eventually_ge (1 / 2) (by norm_num) d,
    params_rpow_eventually_ge 2 (by norm_num) (2 * d)] with lam hlam hddh hsetup hact
  dsimp only
  let p := G.params lam
  let x := h.eval (lam : ℝ)
  let E := (d : ℝ) * p.v
  have hx : 0 < x := hpos lam
  have hddh' : x ≤ (2 : ℝ) ^ ddhExponent p.b εA :=
    hlam.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hddh)
  refine ⟨hddh', ?_, ?_, ?_⟩
  · rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div]
    exact one_div_le_one_div_of_le hx hddh'
  · rw [setupError, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div]
    apply one_div_le_one_div_of_le hx
    rw [Real.sqrt_eq_rpow]
    exact hlam.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsetup)
  · have hs : x ^ 2 ≤ (2 : ℝ) ^ (p.b ^ 2 : ℕ) := calc
      x ^ 2 ≤ ((2 : ℝ) ^ E) ^ 2 := pow_le_pow_left₀ hx.le hlam _
      _ = (2 : ℝ) ^ (E * 2) := by
        conv_lhs => rw [← Real.rpow_natCast]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_cast
      _ ≤ (2 : ℝ) ^ (p.b ^ 2 : ℕ) := by
        rw [← Real.rpow_natCast, Nat.cast_pow, ← Real.rpow_two]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        change (2 * (d : ℝ)) * p.v ≤ (p.b : ℝ) ^ (2 : ℝ) at hact
        convert hact using 1
        dsimp [E]
        ring
    have hp : 0 < (2 : ℝ) ^ (p.b ^ 2 : ℕ) := by positivity
    rw [actionError]
    change x * (1 / (2 : ℝ) ^ (p.b ^ 2 : ℕ)) ≤ 1 / x
    rw [mul_one_div, div_le_div_iff₀ hp hx, one_mul, ← pow_two]
    exact hs

/-- The family-specific eventual action bounds transfer along the bit-length schedule. -/
theorem params_family_bounds (F : G.ActionFamily) :
    ∀ᶠ lam in atTop, F.BoundsHoldAt (G.params lam).b := by
  apply params_b_tendsto.eventually
  filter_upwards [F.eventualSetupBound, F.eventualActBound, F.eventualCohBound] with b hs ha hc
  exact ⟨hs, fun D hD => ha D.pp D hD, fun D hD => hc D.pp D hD⟩

end LevelledHE.Lib.GSetup
end
