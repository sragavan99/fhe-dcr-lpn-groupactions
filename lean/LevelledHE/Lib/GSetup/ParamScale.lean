module

public import LevelledHE.Lib.GRead.Dictionary
public import LevelledHE.Lib.Params.AsymptoticScale

@[expose] public section

namespace LevelledHE.Lib.GSetup

open G Filter Asymptotics

private theorem ceilSqrt_le_self (n : ℕ) : ceilSqrt n ≤ n := by
  simp only [ceilSqrt]
  split
  · rename_i h
    have hs : n.sqrt ≤ n := Nat.sqrt_le_self _
    by_contra! hn
    have he : n.sqrt = n := by omega
    rw [he] at h
    exact (not_lt_of_ge (Nat.le_mul_self _)) h
  · exact Nat.sqrt_le_self _

private theorem ceilSqrt_bounds (n : ℕ) :
    Real.sqrt n ≤ (ceilSqrt n : ℝ) ∧ (ceilSqrt n : ℝ) ≤ Real.sqrt n + 1 := by
  have hs : (n.sqrt : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' n
  have hs' : Real.sqrt n ≤ (n.sqrt : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast (Nat.lt_succ_sqrt' n).le
  simp only [ceilSqrt]
  split
  · push_cast
    exact ⟨hs', by linarith only [hs]⟩
  · rename_i h
    have he : n.sqrt ^ 2 = n := by
      rw [pow_two]
      exact le_antisymm (Nat.sqrt_le n) (not_lt.mp h)
    have he' : Real.sqrt n = (n.sqrt : ℝ) := by
      conv_lhs => rw [← he, Nat.cast_pow, Real.sqrt_sq (by positivity)]
    rw [he']
    exact ⟨le_rfl, by linarith⟩

private theorem square_le_pow_pred (G : ℕ) (hG : 1 ≤ G) : G ^ 2 ≤ 3 * 2 ^ (G - 1) := by
  induction G with
  | zero => omega
  | succ G ih =>
    by_cases h : 3 ≤ G
    · rw [Nat.succ_sub_one]
      have ih' := ih (by omega)
      have hpow : 2 ^ G = 2 ^ (G - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      calc
        (G + 1) ^ 2 ≤ 2 * G ^ 2 := by nlinarith only [h, Nat.mul_le_mul_left G h]
        _ ≤ 3 * 2 ^ G := by rw [hpow]; omega
    · interval_cases G <;> decide

/-- The lower bound on bit length from the fourth power of the rounded size. -/
theorem params_b_fourth (lam : ℕ) : (G.params lam).v ^ 4 + 8 ≤ (G.params lam).b := by
  let p := G.params lam
  have hv : p.v ≤ 2 ^ p.e := Nat.le_pow_clog (by decide) p.v
  apply Nat.add_le_add_right
  calc
    p.v ^ 4 ≤ (2 ^ p.e) ^ 4 := Nat.pow_le_pow_left hv _
    _ = 2 ^ (p.e * 4) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (p.e * max 4 (ceilSqrt p.e)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (le_max_left _ _))

/-- At positive security parameter the rounded size is at least two. -/
theorem params_v_ge_two (lam : ℕ) (h : 1 ≤ lam) : 2 ≤ (G.params lam).v := by
  change 1 < Nat.clog 2 (lam + 2)
  exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)

private theorem params_b_exp_upper (lam : ℕ) : (G.params lam).b ≤ 2 ^ (12 * (G.params lam).v) + 8 := by
  let p := G.params lam
  change p.b ≤ 2 ^ (12 * p.v) + 8
  by_cases h : p.e = 0
  · have hb : p.b = 9 := by simp [G.Params.b, h]
    rw [hb]
    have := Nat.pow_pos (a := 2) (n := 12 * p.v) (by decide)
    omega
  have he : 1 ≤ p.e := by omega
  have h₁ : max 4 (ceilSqrt p.e) ≤ 4 * p.e := by
    have h₂ := ceilSqrt_le_self p.e
    omega
  have h₂ : p.e ^ 2 ≤ 3 * 2 ^ (p.e - 1) := square_le_pow_pred _ he
  have h₃ : 2 ^ (p.e - 1) < p.v :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : p.e - 1 < p.e)
  have hex : p.e * max 4 (ceilSqrt p.e) ≤ 12 * p.v := calc
    _ ≤ p.e * (4 * p.e) := Nat.mul_le_mul_left _ h₁
    _ = 4 * p.e ^ 2 := by ring
    _ ≤ 12 * p.v := by omega
  exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hex) _

private theorem params_log_b_sub (lam : ℕ) :
    Real.logb 2 ((G.params lam).b - 8 : ℕ) =
      ((G.params lam).e * max 4 (ceilSqrt (G.params lam).e) : ℕ) := by
  rw [G.Params.b, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]

/-- The logarithm of the bit-length parameter dominates the paper's fractional power scale. -/
theorem params_log_b_lower (lam : ℕ) :
    (Real.logb 2 (G.params lam).v) ^ (3 / 2 : ℝ) ≤ Real.logb 2 ((G.params lam).b - 8 : ℕ) := by
  let p := G.params lam
  have hv₁ : (1 : ℝ) ≤ p.v := by exact_mod_cast Params.one_le_logLam lam
  have hlog : 0 ≤ Real.logb 2 p.v := Real.logb_nonneg (by norm_num) hv₁
  rw [params_log_b_sub, Nat.cast_mul]
  calc
    (Real.logb 2 p.v) ^ (3 / 2 : ℝ) ≤ (p.e : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hlog (Params.logb_le_clog p.v) (by norm_num)
    _ = (p.e : ℝ) * Real.sqrt p.e := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity : (0 : ℝ) ≤ p.e) (by norm_num)]
      congr 1
      norm_num
    _ ≤ (p.e : ℝ) * (↑(max 4 (ceilSqrt p.e)) : ℝ) :=
      mul_le_mul_of_nonneg_left ((ceilSqrt_bounds p.e).1.trans
        (by exact_mod_cast le_max_right 4 (ceilSqrt p.e))) (by positivity)

/-- All finite assertions of Lemma g-params(a), ahead of the size asymptotics. -/
theorem params_finite (lam : ℕ) :
    let p := G.params lam
    p.v ^ 4 + 8 ≤ p.b ∧ p.b ≤ 2 ^ (12 * p.v) + 8 ∧
      (Real.logb 2 p.v) ^ (3 / 2 : ℝ) ≤ Real.logb 2 (p.b - 8 : ℕ) ∧
      (1 ≤ lam → 2 ≤ p.v) ∧ p.dictionaryList.length = p.J :=
  ⟨params_b_fourth lam, params_b_exp_upper lam, params_log_b_lower lam,
    params_v_ge_two lam, GRead.dictionaryList_length (G.params lam).grid⟩

theorem params_log_b_bounds_of_pos (lam : ℕ) (hlam : 1 ≤ lam) :
    let p := G.params lam
    let t := Real.logb 2 p.v
    t ^ (3 / 2 : ℝ) ≤ Real.logb 2 p.b ∧ Real.logb 2 p.b ≤ 13 * t ^ (3 / 2 : ℝ) := by
  dsimp only
  let p := G.params lam
  let t := Real.logb 2 p.v
  have hv : 2 ≤ p.v := params_v_ge_two lam hlam
  have ht : 1 ≤ t := by
    simpa [t, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ p.v by exact_mod_cast hv))
  have ht₀ : 0 ≤ t := by positivity
  have he : (p.e : ℝ) ≤ 2 * t := by
    have h := Params.clog_le_logb_add_one (by omega : 1 ≤ p.v)
    change (p.e : ℝ) ≤ t + 1 at h
    linarith only [h, ht]
  have hex : (↑(max 4 (ceilSqrt p.e)) : ℝ) ≤ 6 * Real.sqrt t := by
    have hs₁ : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht
    have hs₂ : Real.sqrt p.e ≤ 2 * Real.sqrt t := by
      have h : (p.e : ℝ) ≤ 4 * t := by linarith only [he, ht]
      have h' := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) t, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h'
    rw [Nat.cast_max]
    apply max_le
    · norm_cast
      linarith only [hs₁]
    · have hs₃ := (ceilSqrt_bounds p.e).2
      linarith only [hs₁, hs₂, hs₃]
  have hb₈ : 8 ≤ p.b - 8 := by
    have h : p.v ^ 4 + 8 ≤ p.b := params_b_fourth lam
    have h' : 2 ^ 4 ≤ p.v ^ 4 := Nat.pow_le_pow_left hv _
    omega
  have hb_double : p.b ≤ 2 * (p.b - 8) := by omega
  have hbpos : (0 : ℝ) < (p.b - 8 : ℕ) := by exact_mod_cast (show 0 < p.b - 8 by omega)
  change t ^ (3 / 2 : ℝ) ≤ Real.logb 2 p.b ∧ Real.logb 2 p.b ≤ 13 * t ^ (3 / 2 : ℝ)
  constructor
  · exact (params_log_b_lower lam).trans (Real.logb_le_logb_of_le (by norm_num) hbpos (by
      exact_mod_cast (Nat.sub_le p.b 8)))
  have ht_eq : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' ht₀ (by norm_num)]
    congr 1
    norm_num
  calc
    Real.logb 2 p.b ≤ Real.logb 2 (2 * (↑(p.b - 8 : ℕ) : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (show 0 < p.b by omega))
        (by exact_mod_cast hb_double)
    _ = 1 + Real.logb 2 ((p.b - 8 : ℕ) : ℝ) := by
      rw [Real.logb_mul (by norm_num) hbpos.ne', Real.logb_self_eq_one (by norm_num)]
    _ ≤ 1 + 12 * t ^ (3 / 2 : ℝ) := by
      change 1 + Real.logb 2 ((G.params lam).b - 8 : ℕ) ≤ _
      rw [params_log_b_sub, Nat.cast_mul, ht_eq]
      have hm := mul_le_mul he hex (by positivity) (show 0 ≤ 2 * t by positivity)
      change (p.e : ℝ) * ↑(max 4 (ceilSqrt p.e)) ≤ _ at hm
      linarith only [hm]
    _ ≤ 13 * t ^ (3 / 2 : ℝ) := by
      linarith only [Real.one_le_rpow ht (by norm_num : (0 : ℝ) ≤ 3 / 2)]

/-- The logarithmic growth bound in Lemma g-params(a). -/
theorem params_log_b_isBigO :
    (fun lam : ℕ => Real.logb 2 (G.params lam).b) =O[atTop]
      (fun lam => (Real.logb 2 (G.params lam).v) ^ (3 / 2 : ℝ)) := by
  apply Params.isBigO_of_eventually_le_mul (C := 13) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with lam hlam
  obtain ⟨hL, hU⟩ := params_log_b_bounds_of_pos lam hlam
  exact ⟨(Real.rpow_nonneg (Real.logb_nonneg (by norm_num) (by
    exact_mod_cast Params.one_le_logLam lam)) _).trans hL, hU⟩

end LevelledHE.Lib.GSetup
end
