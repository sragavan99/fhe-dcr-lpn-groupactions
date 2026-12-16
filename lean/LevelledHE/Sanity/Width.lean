module

public import LevelledHE.Defs.Params
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The absolute width constant of `thm_p1_levelled` (L20)

`thm:p1-levelled`, paper-v2 intro.tex at f8b6d4a6, gives ciphertexts of `O(log^{θ+2} λ)` bits.
By `prelims.tex`, the constant is absolute. `thm_p1_levelled` chooses `B` before the parameters
(decision L20). `width_bound` proves the bound at the level of
`params`: one constant `65536`, chosen before `α, θ, δ'`, bounds `4 t ν` (and the clear-branch width
`1`) by `65536 · log₂^{θ+2} n` for all large `n`; only the threshold depends on the template. The
roundings: `t = ⌈v^θ⌉ < v^θ + 1`, `ν < 8192(v² + 1)` (the power-of-two rounding, the one loss that
does not vanish, so the limit is `32768`), `v = ⌈log(n+2)⌉ ≤ log₂ n + 2`.
-/

@[expose] public section

open Real Filter Topology

namespace LevelledHE.Sanity.Width

open LevelledHE

lemma params_t (α θ δ' : ℚ) (n : ℕ) :
    (params α θ δ' n).t = ⌈((logLam n : ℕ) : ℝ) ^ (θ : ℝ)⌉₊ := rfl

lemma params_nu (α θ δ' : ℚ) (n : ℕ) :
    (params α θ δ' n).nu = 2 ^ Nat.clog 2 (4096 * (logLam n ^ 2 + 1)) := rfl

/-- `v = ⌈log(n+2)⌉ ≤ log₂ n + 2` for `n ≥ 2`. -/
lemma logLam_le (n : ℕ) (hn : 2 ≤ n) : (logLam n : ℝ) ≤ logb 2 n + 2 := by
  unfold logLam
  set v := Nat.clog 2 (n + 2) with hv
  have hv1 : 1 ≤ v := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
  have hlt : 2 ^ (v - 1) < n + 2 := by
    have := Nat.pow_pred_clog_lt_self 2 (x := n + 2) (by omega)
    simpa [Nat.pred_eq_sub_one] using this
  have hlt' : (2 : ℝ) ^ ((v : ℝ) - 1) < 2 * (n : ℝ) := by
    have h1 : (2 : ℝ) ^ ((v : ℝ) - 1) = ((2 ^ (v - 1) : ℕ) : ℝ) := by
      rw [show ((v : ℝ) - 1) = ((v - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub hv1]; ring]
      rw [rpow_natCast]; push_cast; ring
    rw [h1]
    have : ((2 ^ (v - 1) : ℕ) : ℝ) < (n : ℝ) + 2 := by exact_mod_cast hlt
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnpos : (0 : ℝ) < n := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                 linarith
  have := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < 2 * n)).2 hlt'
  rw [Real.logb_mul (by norm_num) hnpos.ne', Real.logb_self_eq_one (by norm_num)] at this
  linarith

/-- `t = ⌈v^θ⌉ < v^θ + 1`. -/
lemma t_lt (α θ δ' : ℚ) (n : ℕ) :
    ((params α θ δ' n).t : ℝ) < ((logLam n : ℕ) : ℝ) ^ (θ : ℝ) + 1 := by
  rw [params_t]; exact Nat.ceil_lt_add_one (by positivity)

/-- `ν = 2^{⌈log(4096(v²+1))⌉} < 8192(v²+1)`. -/
lemma nu_lt (α θ δ' : ℚ) (n : ℕ) :
    (params α θ δ' n).nu < 8192 * (logLam n ^ 2 + 1) := by
  rw [params_nu]
  set y := 4096 * (logLam n ^ 2 + 1) with hy_def
  have hy : 1 < y := by have := Nat.zero_le (logLam n ^ 2); simp only [y]; omega
  have hc : 1 ≤ Nat.clog 2 y := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) hy)
  have := Nat.pow_pred_clog_lt_self 2 hy
  have e : 2 ^ Nat.clog 2 y = 2 * 2 ^ (Nat.clog 2 y).pred := by
    rw [← pow_succ']; congr 1
  omega

/-- The analytic core: eventually `((x+2)^θ+1)((x+2)²+1) ≤ 2 x^{θ+2}` as `x → ∞`, for `θ > 0`. -/
lemma core (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ x : ℝ in atTop, ((x + 2) ^ θ + 1) * ((x + 2) ^ 2 + 1) ≤ 2 * x ^ (θ + 2) := by
  set h : ℝ → ℝ := fun x => ((1 + 2 / x) ^ θ + (x ^ θ)⁻¹) * ((1 + 2 / x) ^ 2 + (x ^ 2)⁻¹)
  have h1 : Tendsto (fun x : ℝ => 1 + 2 / x) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ => 2 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hA : Tendsto (fun x : ℝ => (1 + 2 / x) ^ θ) atTop (𝓝 1) := by
    simpa using h1.rpow_const (Or.inl one_ne_zero)
  have hB : Tendsto (fun x : ℝ => (x ^ θ)⁻¹) atTop (𝓝 0) :=
    (tendsto_rpow_atTop hθ).inv_tendsto_atTop
  have hC : Tendsto (fun x : ℝ => (1 + 2 / x) ^ 2) atTop (𝓝 1) := by
    simpa using h1.pow 2
  have hD : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
  have hh : Tendsto h atTop (𝓝 1) := by
    simpa [h] using (hA.add hB).mul (hC.add hD)
  filter_upwards [(tendsto_order.1 hh).2 2 one_lt_two, eventually_gt_atTop 0] with x hx hx0
  have e1 : (x + 2) ^ θ + 1 = x ^ θ * ((1 + 2 / x) ^ θ + (x ^ θ)⁻¹) := by
    have hxθ : 0 < x ^ θ := rpow_pos_of_pos hx0 θ
    rw [mul_add, mul_inv_cancel₀ hxθ.ne', ← mul_rpow hx0.le (by positivity)]
    congr 2; field_simp
  have e2 : (x + 2) ^ 2 + 1 = x ^ 2 * ((1 + 2 / x) ^ 2 + (x ^ 2)⁻¹) := by
    field_simp
  have e3 : x ^ (θ + 2) = x ^ θ * x ^ (2 : ℕ) := by
    rw [rpow_add hx0, rpow_two]
  rw [e1, e2, e3]
  have hpos : 0 < x ^ θ * x ^ 2 := by positivity
  calc x ^ θ * ((1 + 2 / x) ^ θ + (x ^ θ)⁻¹) * (x ^ 2 * ((1 + 2 / x) ^ 2 + (x ^ 2)⁻¹))
      = (x ^ θ * x ^ 2) * h x := by simp only [h]; ring
    _ ≤ (x ^ θ * x ^ 2) * 2 := by exact mul_le_mul_of_nonneg_left hx.le hpos.le
    _ = 2 * (x ^ θ * x ^ (2 : ℕ)) := by ring

/-- The width bound of `thm_p1_levelled` uses one constant `65536` for every template with
`θ ≥ 1`, bounds `4 t ν` by `65536 · log₂^{θ+2} n` for all large `n` (and also bounds the clear-branch
width `1`). Here `∀ α θ δ'` comes after the constant. -/
theorem width_bound :
    ∀ α θ δ' : ℚ, 1 ≤ θ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((4 * (params α θ δ' n).t * (params α θ δ' n).nu : ℕ) : ℝ) ≤
        65536 * Real.logb 2 n ^ ((θ : ℝ) + 2) ∧
      (1 : ℝ) ≤ 65536 * Real.logb 2 n ^ ((θ : ℝ) + 2) := by
  intro α θ δ' hθ
  have hθr : (0 : ℝ) < θ := by exact_mod_cast (show (0 : ℚ) < θ by linarith)
  -- `log₂ n → ∞`
  have hlog : Tendsto (fun n : ℕ => logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hev := (hlog.eventually (core θ hθr)).and
    ((hlog.eventually (eventually_ge_atTop (1 : ℝ))).and (eventually_ge_atTop 2))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hcore, hx1, hn2⟩ := hn₀ n hn
  set x := logb 2 (n : ℝ)
  have hv0 : (0 : ℝ) ≤ ((logLam n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hvx : ((logLam n : ℕ) : ℝ) ≤ x + 2 := logLam_le n hn2
  have ht : ((params α θ δ' n).t : ℝ) ≤ (x + 2) ^ (θ : ℝ) + 1 := by
    have h1 := t_lt α θ δ' n
    have h2 : ((logLam n : ℕ) : ℝ) ^ (θ : ℝ) ≤ (x + 2) ^ (θ : ℝ) := rpow_le_rpow hv0 hvx hθr.le
    linarith
  have hnu : ((params α θ δ' n).nu : ℝ) ≤ 8192 * ((x + 2) ^ 2 + 1) := by
    have h := (Nat.cast_lt (α := ℝ)).2 (nu_lt α θ δ' n)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at h
    have h2 : ((logLam n : ℕ) : ℝ) ^ 2 ≤ (x + 2) ^ 2 := pow_le_pow_left₀ hv0 hvx 2
    linarith
  have hxpow : 1 ≤ x ^ ((θ : ℝ) + 2) := one_le_rpow hx1 (by linarith)
  refine ⟨?_, by linarith⟩
  push_cast
  have ht0 : (0 : ℝ) ≤ (params α θ δ' n).t := by positivity
  have hnu0 : (0 : ℝ) ≤ (params α θ δ' n).nu := by positivity
  calc 4 * ((params α θ δ' n).t : ℝ) * (params α θ δ' n).nu
      ≤ 4 * ((x + 2) ^ (θ : ℝ) + 1) * (8192 * ((x + 2) ^ 2 + 1)) := by
        gcongr
    _ = 32768 * (((x + 2) ^ (θ : ℝ) + 1) * ((x + 2) ^ 2 + 1)) := by ring
    _ ≤ 32768 * (2 * x ^ ((θ : ℝ) + 2)) := by gcongr
    _ = 65536 * x ^ ((θ : ℝ) + 2) := by ring

end LevelledHE.Sanity.Width

end
