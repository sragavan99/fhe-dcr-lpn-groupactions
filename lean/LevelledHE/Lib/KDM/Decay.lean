module

public import LevelledHE.Defs.Amend.KDM
public import LevelledHE.Lib.Params.Estimates
public import LevelledHE.Statements.lem_param_asymptotics

@[expose] public section

namespace LevelledHE.Lib.KDM

open Filter
open Lib.Params
open Sanity.Params

/-- The sampling parameter leaves at least one half of the squared-advantage coefficient. -/
theorem Xi_ge_sixteen_mul_t {α θ δ' : ℚ} {lam : ℕ}
    (h : SetupTests α θ δ' lam) :
    16 * (params α θ δ' lam).t ≤ (params α θ δ' lam).Xi := by
  let p := params α θ δ' lam
  have ht : 64 ≤ p.t := h.t_ge
  obtain ⟨l, hl⟩ := Rlist_cons α θ δ' lam
  have hR : 1 ≤ p.Rlist.length := by change 1 ≤ (params α θ δ' lam).Rlist.length; simp [hl]
  have hH : p.t ≤ p.H := by
    have he : p.H = 1201 * p.t * (16 * p.t ^ 2 + 1) ^ 3 * p.Gamma := H_eq α θ δ' lam
    have hΓ : 1 ≤ p.Gamma := by
      change 1 ≤ (params α θ δ' lam).Gamma
      rw [Gamma_eq]
      omega
    rw [he]
    calc p.t = 1 * p.t * 1 ^ 3 * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.le_refl _))
          (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)) hΓ
  have hK : 1 ≤ p.Kstar := by
    change 1 ≤ (params α θ δ' lam).Kstar
    rw [Kstar_eq]
    have : 0 < p.t := by omega
    exact Nat.succ_le_of_lt (show 0 < 2 ^ 14 * p.t ^ 2 by positivity)
  change 16 * p.t ≤ p.Xi
  rw [show p.Xi = 2 ^ 14 * p.H * p.Kstar * p.Rlist.length from Xi_eq α θ δ' lam]
  calc 16 * p.t = 16 * p.t * 1 * 1 := by simp
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hH) hK) hR

private theorem four_mul_add_one_le_two_pow {t : ℕ} (ht : 5 ≤ t) : 4 * t + 1 ≤ 2 ^ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 5 + (k + 1) = (5 + k) + 1 by omega, pow_succ]
    omega

private theorem exbSamplingError_le {P : SchemeParams} {extra : ℕ}
    (ht : 5 ≤ P.t) (hV : numVars P.toTransitionParams + 1 ≤ 2 ^ P.t) (he : extra ≤ 1) :
    exbSamplingError P extra ≤ (2 : ℝ) ^ (2 * (P.t : ℝ) - (P.t : ℝ) ^ 2) := by
  let t : ℝ := P.t
  let V := numVars P.toTransitionParams
  have hlog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hunit : Real.exp (-(2 * t ^ 2)) ≤ (2 : ℝ) ^ (-(t ^ 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right hlog (sq_nonneg t)
    linarith only [this, sq_nonneg t]
  have hcount : 4 * P.t * V + (4 * P.t + extra) ≤ (2 : ℕ) ^ P.t * 2 ^ P.t := by
    calc
      _ ≤ (4 * P.t + 1) * (V + 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        omega
      _ ≤ _ := Nat.mul_le_mul (four_mul_add_one_le_two_pow ht) hV
  change ((4 * P.t * V : ℕ) : ℝ) * (2 : ℝ) ^ (-(t ^ 2)) +
    ((4 * P.t + extra : ℕ) : ℝ) * Real.exp (-(2 * t ^ 2)) ≤ _
  calc
    _ ≤ ((4 * P.t * V + (4 * P.t + extra) : ℕ) : ℝ) * (2 : ℝ) ^ (-(t ^ 2)) := by
      rw [Nat.cast_add (4 * P.t * V) (4 * P.t + extra), add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hunit (Nat.cast_nonneg (4 * P.t + extra))) _
    _ ≤ ((2 : ℝ) ^ t * (2 : ℝ) ^ t) * (2 : ℝ) ^ (-(t ^ 2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp only [t]
      rw [Real.rpow_natCast]
      exact_mod_cast hcount
    _ = _ := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 2
      ring

/-- The linear and squared sampler errors satisfy the two eventual bounds in Appendix KDM. -/
theorem loss_eventually_le (hp : Statements.lem_param_asymptotics) (hpc : Statements.lem_prime_counts)
    {εD δ εL : ℝ} {α θ δ' : ℚ} (h : IsTemplate εD δ εL α θ δ') :
    ∀ᶠ lam in atTop,
      let P := params α θ δ' lam
      2 * (8 * (P.t : ℝ) / P.Xi + exbSamplingError P 0) ≤ 17 * (P.t : ℝ) / P.Xi ∧
      exbSamplingError P 1 ≤ (2 : ℝ) ^ (-((Real.logb 2 lam) ^ 2) / 2) := by
  obtain ⟨C, _, hX⟩ := eventually_clog_Xi_bound hpc h.one_le_theta α δ'
  obtain ⟨D, _, hV⟩ := eventually_clog_numVars_bound hpc h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, htests, _⟩ := hp εD δ εL α θ δ' h
  have hlog (B : ℝ) : ∀ᶠ lam in atTop, B * logParameterScale lam ≤ parameterScale lam := by
    filter_upwards [eventually_mul_logParameterScale_pow_lt_rpow (s := 1) one_pos B 1] with lam hi
    simpa only [pow_one, Real.rpow_one] using hi.le
  filter_upwards [hX, hV, hlog C, hlog D, htests, logLam_bounds,
    tendsto_logSize.eventually_ge_atTop 0] with lam hX hV hC hD htests hs hs₀
  let p := params α θ δ' lam
  let t : ℝ := p.t
  have hv : logLam lam ≤ p.t := logLam_le_t h.one_le_theta α δ' lam
  have hvr : parameterScale lam ≤ t := by
    change (logLam lam : ℝ) ≤ (p.t : ℝ)
    exact_mod_cast hv
  have hx : p.Xi ≤ 2 ^ p.t :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.cast_le.mp (hX.trans (hC.trans hvr))))
  have hV' : numVars p.toTransitionParams + 1 ≤ 2 ^ p.t :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.cast_le.mp (hV.trans (hD.trans hvr))))
  have ht : 64 ≤ p.t := htests.t_ge
  have htr : (64 : ℝ) ≤ t := by
    change (64 : ℝ) ≤ (p.t : ℝ)
    exact_mod_cast ht
  have hXr : (p.Xi : ℝ) ≤ (2 : ℝ) ^ t := by
    change (p.Xi : ℝ) ≤ (2 : ℝ) ^ (p.t : ℝ)
    rw [Real.rpow_natCast]
    exact_mod_cast hx
  have hXpos : (0 : ℝ) < p.Xi := by
    have hnat : 16 * p.t ≤ p.Xi := Xi_ge_sixteen_mul_t htests
    exact_mod_cast (show 0 < p.Xi by omega)
  have hE (extra : ℕ) (he : extra ≤ 1) :=
    exbSamplingError_le (P := p) (by omega) hV' he
  have hdecay : exbSamplingError p 0 ≤ t / (2 * p.Xi) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (2 : ℝ) ^ (2 * t - t ^ 2) * (2 * (2 : ℝ) ^ t) := by
        exact mul_le_mul (hE 0 (by decide)) (mul_le_mul_of_nonneg_left hXr (by norm_num))
          (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((2 * t - t ^ 2) + (1 + t)) := by
        rw [Real.rpow_add (by norm_num) (2 * t - t ^ 2) (1 + t),
          Real.rpow_add (by norm_num) 1 t, Real.rpow_one]
      _ = (2 : ℝ) ^ (3 * t + 1 - t ^ 2) := by
        exact congrArg ((2 : ℝ) ^ ·) (by ring)
      _ ≤ 1 := by
        rw [← Real.rpow_zero 2]
        apply (Real.rpow_le_rpow_left_iff (by norm_num)).2
        nlinarith only [htr, mul_nonneg (show 0 ≤ t - 64 by linarith) (show 0 ≤ t by positivity)]
      _ ≤ t := by linarith only [htr]
  constructor
  · change 2 * (8 * t / p.Xi + exbSamplingError p 0) ≤ 17 * t / p.Xi
    rw [show t / (2 * (p.Xi : ℝ)) = (t / p.Xi) / 2 by field_simp] at hdecay
    rw [mul_div_assoc, mul_div_assoc]
    linarith only [hdecay]
  · apply (hE 1 (by decide)).trans
    apply (Real.rpow_le_rpow_left_iff (by norm_num)).2
    have hs' : Real.logb 2 (lam : ℝ) ≤ t := hs.1.trans hvr
    have hsq : (Real.logb 2 (lam : ℝ)) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs₀ hs' 2
    change 2 * t - t ^ 2 ≤ -(Real.logb 2 (lam : ℝ) ^ 2) / 2
    nlinarith only [hsq, mul_nonneg (show 0 ≤ t - 4 by linarith) (show 0 ≤ t by positivity)]

end LevelledHE.Lib.KDM

end
