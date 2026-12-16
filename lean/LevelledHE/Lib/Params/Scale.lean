module

public import LevelledHE.Lib.Params.Growth
public import LevelledHE.Sanity.Params
public import LevelledHE.Statements.lem_prime_counts

/-! Bounds for the bit length, the small primes, and the LPN dimensions. -/

@[expose] public section

namespace LevelledHE.Lib.Params

open Real Filter Asymptotics Sanity.Params

variable {α θ δ' : ℚ}

theorem logLam_rpow_le_t (α θ δ' : ℚ) (lam : ℕ) :
    (logLam lam : ℝ) ^ (θ : ℝ) ≤ ((params α θ δ' lam).t : ℝ) := by
  rw [t_eq]
  exact Nat.le_ceil _

theorem logLam_le_t (hθ : 1 ≤ θ) (α δ' : ℚ) (lam : ℕ) :
    logLam lam ≤ (params α θ δ' lam).t := by
  have hv : (1 : ℝ) ≤ logLam lam := by exact_mod_cast one_le_logLam lam
  have hθ' : (1 : ℝ) ≤ θ := by exact_mod_cast hθ
  apply (Nat.cast_le (α := ℝ)).mp
  calc
    (logLam lam : ℝ) = (logLam lam : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (logLam lam : ℝ) ^ (θ : ℝ) := Real.rpow_le_rpow_of_exponent_le hv hθ'
    _ ≤ ((params α θ δ' lam).t : ℝ) := logLam_rpow_le_t α θ δ' lam

theorem eventually_t_ge (hθ : 1 ≤ θ) (α δ' : ℚ) (m : ℕ) :
    ∀ᶠ lam in atTop, m ≤ (params α θ δ' lam).t := by
  filter_upwards [logLam_bounds, tendsto_logSize.eventually_ge_atTop (m : ℝ)] with lam hl h
  exact (Nat.cast_le.mp (h.trans hl.1)).trans (logLam_le_t hθ α δ' lam)

theorem eventually_t_bounds (hθ : 0 ≤ θ) (α δ' : ℚ) :
    ∀ᶠ lam in atTop,
      logSize lam ^ (θ : ℝ) ≤ ((params α θ δ' lam).t : ℝ) ∧
      ((params α θ δ' lam).t : ℝ) ≤ (2 * (2 : ℝ) ^ (θ : ℝ)) * logSize lam ^ (θ : ℝ) := by
  have hθ' : (0 : ℝ) ≤ θ := by exact_mod_cast hθ
  filter_upwards [logLam_bounds, tendsto_logSize.eventually_ge_atTop 1] with lam hv hx
  refine ⟨(Real.rpow_le_rpow (zero_le_one.trans hx) hv.1 hθ').trans (logLam_rpow_le_t α θ δ' lam), ?_⟩
  have hv₀ : (0 : ℝ) ≤ logLam lam := Nat.cast_nonneg _
  have hv₁ : (1 : ℝ) ≤ logLam lam := by exact_mod_cast one_le_logLam lam
  calc
    ((params α θ δ' lam).t : ℝ) ≤ (logLam lam : ℝ) ^ (θ : ℝ) + 1 :=
      (Sanity.Width.t_lt α θ δ' lam).le
    _ ≤ 2 * (logLam lam : ℝ) ^ (θ : ℝ) := by
      linarith only [Real.one_le_rpow hv₁ hθ']
    _ ≤ 2 * (2 * logSize lam) ^ (θ : ℝ) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv₀ hv.2 hθ') (by norm_num)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hx), mul_assoc]

theorem t_isTheta (hθ : 0 ≤ θ) (α δ' : ℚ) :
    (fun lam => ((params α θ δ' lam).t : ℝ)) =Θ[atTop] fun lam => logSize lam ^ (θ : ℝ) := by
  apply isTheta_of_eventually_bounds (c := 1) (C := 2 * (2 : ℝ) ^ (θ : ℝ)) (by norm_num)
  filter_upwards [eventually_t_bounds hθ α δ', tendsto_logSize.eventually_ge_atTop 1] with lam ht h
  exact ⟨Real.rpow_nonneg (zero_le_one.trans h) _, by simpa only [one_mul] using ht.1, ht.2⟩

theorem two_ceil_le_nstar (α θ δ' : ℚ) (lam : ℕ) :
    2 * ⌈(logLam lam : ℝ) ^ (α : ℝ)⌉₊ ≤ (params α θ δ' lam).nstar := by
  rw [nstar_eq]
  exact Nat.le_pow_clog (by decide) _

theorem nstar_le_four_ceil (α θ δ' : ℚ) (lam : ℕ) :
    (params α θ δ' lam).nstar ≤ 4 * ⌈(logLam lam : ℝ) ^ (α : ℝ)⌉₊ := by
  rw [nstar_eq]
  have hv : (0 : ℝ) < logLam lam := by exact_mod_cast one_le_logLam lam
  have hc := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hv (α : ℝ))
  exact (pow_clog_le_two_mul (by omega)).trans (by omega)

theorem two_logLam_rpow_le_nstar (α θ δ' : ℚ) (lam : ℕ) :
    2 * (logLam lam : ℝ) ^ (α : ℝ) ≤ ((params α θ δ' lam).nstar : ℝ) := by
  have h : (2 : ℝ) * (⌈(logLam lam : ℝ) ^ (α : ℝ)⌉₊ : ℝ) ≤ (params α θ δ' lam).nstar := by
    exact_mod_cast two_ceil_le_nstar α θ δ' lam
  exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)).trans h

theorem four_t_le_two_n_add_one (hθα : θ ≤ α) (δ' : ℚ) (lam r : ℕ) :
    4 * (params α θ δ' lam).t ≤ 2 * (params α θ δ' lam).n r + 1 := by
  have hv : (1 : ℝ) ≤ logLam lam := by exact_mod_cast one_le_logLam lam
  have hθα' : (θ : ℝ) ≤ (α : ℝ) := by exact_mod_cast hθα
  have hc := Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hv hθα')
  have hn := two_ceil_le_nstar α θ δ' lam
  rw [t_eq, SchemeParams.n]
  omega

theorem eventually_nstar_bounds (hα : 0 ≤ α) (θ δ' : ℚ) :
    ∀ᶠ lam in atTop,
      2 * logSize lam ^ (α : ℝ) ≤ ((params α θ δ' lam).nstar : ℝ) ∧
      ((params α θ δ' lam).nstar : ℝ) ≤ (8 * (2 : ℝ) ^ (α : ℝ)) * logSize lam ^ (α : ℝ) := by
  have hα' : (0 : ℝ) ≤ α := by exact_mod_cast hα
  filter_upwards [logLam_bounds, tendsto_logSize.eventually_ge_atTop 1] with lam hv hx
  have hv₀ : (0 : ℝ) ≤ logLam lam := Nat.cast_nonneg _
  have hv₁ : (1 : ℝ) ≤ logLam lam := by exact_mod_cast one_le_logLam lam
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hx) hv.1 hα')
      (by norm_num)).trans (two_logLam_rpow_le_nstar α θ δ' lam)
  · calc
      ((params α θ δ' lam).nstar : ℝ) ≤ 4 * (⌈(logLam lam : ℝ) ^ (α : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast nstar_le_four_ceil α θ δ' lam
      _ ≤ 4 * ((logLam lam : ℝ) ^ (α : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (Real.rpow_nonneg hv₀ _)).le (by norm_num)
      _ ≤ 8 * (logLam lam : ℝ) ^ (α : ℝ) := by linarith only [Real.one_le_rpow hv₁ hα']
      _ ≤ 8 * (2 * logSize lam) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv₀ hv.2 hα') (by norm_num)
      _ = _ := by rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hx), mul_assoc]

theorem eventually_small_prime_bounds (hpc : Statements.lem_prime_counts) (hθ : 1 ≤ θ) (α δ' : ℚ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ lam in atTop,
      ((params α θ δ' lam).Rlist.length : ℝ) ≤ C * logLogSize lam ∧
      ∀ r ∈ (params α θ δ' lam).Rlist, (r : ℝ) ≤ C * logLogSize lam := by
  have hθ' : (1 : ℝ) ≤ θ := by exact_mod_cast hθ
  let A : ℝ := 2 * (2 : ℝ) ^ (θ : ℝ)
  let B : ℝ := Real.logb 2 (A + 1) + θ
  let D : ℝ := 65 * (22 + 4 * B)
  have hA : 1 ≤ A := by linarith only [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ θ)]
  have hB : 0 ≤ B := add_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) (zero_le_one.trans hθ')
  have hD : 0 ≤ D := by positivity
  refine ⟨D + 1, by linarith, ?_⟩
  filter_upwards [eventually_t_ge hθ α δ' 64, eventually_t_bounds (zero_le_one.trans hθ) α δ',
    tendsto_logSize.eventually_ge_atTop 1, tendsto_logLogSize.eventually_ge_atTop 1] with lam ht ht' hx hy
  let p := params α θ δ' lam
  have hp : (0 : ℝ) < (p.t : ℝ) + 1 := by positivity
  have hxθ : 1 ≤ logSize lam ^ (θ : ℝ) := Real.one_le_rpow hx (zero_le_one.trans hθ')
  have ht'' : (p.t : ℝ) + 1 ≤ (A + 1) * logSize lam ^ (θ : ℝ) := by
    rw [add_mul, one_mul]
    exact add_le_add ht'.2 hxθ
  have hlogt : Real.logb 2 ((p.t : ℝ) + 1) ≤ B * logLogSize lam :=
    logb_le_mul_logb_of_le_mul_rpow hy (zero_lt_one.trans_le hx) (by linarith) hp ht''
  have hlogT : Real.logb 2 (p.T : ℝ) ≤ 22 + 4 * Real.logb 2 ((p.t : ℝ) + 1) := by
    have ht₀ : 0 < p.t := (by decide : 0 < 64).trans_le ht
    have hpow : 0 < p.t ^ 2 := pow_pos ht₀ 2
    have hylow : 4096 * p.t ^ 2 ≤ p.y := by
      rw [y_eq]
      exact Nat.le_pow_clog (by decide) _
    have hyhi : p.y ≤ 8192 * p.t ^ 2 := by
      have hb : 1 < 4096 * p.t ^ 2 := by omega
      have hc := Nat.clog_pos (by decide : 1 < 2) hb
      have h := Nat.pow_pred_clog_lt_self 2 hb
      rw [Nat.pred_eq_sub_one] at h
      rw [y_eq, ← show Nat.clog 2 (4096 * p.t ^ 2) - 1 + 1 =
        Nat.clog 2 (4096 * p.t ^ 2) by omega, pow_succ']
      omega
    have hTpos : 0 < p.T := by
      change 0 < 4 * p.t * (2 * p.y - 2)
      exact Nat.mul_pos (by omega) (by omega)
    have hT : p.T ≤ 2 ^ 22 * (p.t + 1) ^ 4 := by
      rw [T_eq]
      calc
        4 * p.t * (2 * p.y - 2) ≤ 4 * p.t * (2 * (8192 * p.t ^ 2)) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = 65536 * p.t ^ 3 := by ring
        _ ≤ 2 ^ 22 * (p.t + 1) ^ 4 :=
          Nat.mul_le_mul (by decide)
            ((Nat.pow_le_pow_left (Nat.le_succ p.t) 3).trans
              (Nat.pow_le_pow_right (by omega) (by decide)))
    calc
      Real.logb 2 (p.T : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ 22 * ((p.t : ℝ) + 1) ^ 4) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hTpos) (by exact_mod_cast hT)
      _ = 22 + 4 * Real.logb 2 ((p.t : ℝ) + 1) := by
        rw [Real.logb_mul (by positivity) (pow_ne_zero _ hp.ne'), Real.logb_pow, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
  have hrlim (r : ℕ) (hr : r ∈ p.Rlist) : (r : ℝ) < D * logLogSize lam := by
    have hr' : r ∈ p.toTransitionParams.R := List.mem_toFinset.mpr hr
    have hprime := (hpc.2 α θ δ' lam ht).2.1.2 r hr'
    change (r : ℝ) < 65 * Real.logb 2 (p.T : ℝ) at hprime
    apply hprime.trans_le
    dsimp [D]
    have h22 : (22 : ℝ) ≤ 22 * logLogSize lam := by linarith only [hy]
    linarith only [hlogT, hlogt, h22]
  have hsubset : p.Rlist.toFinset ⊆ Finset.range ⌈D * logLogSize lam⌉₊ := by
    intro r hr
    exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (hrlim r (List.mem_toFinset.mp hr)))
  have hcard := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup ((lists_sorted α θ δ' lam).2.imp ne_of_lt), Finset.card_range] at hcard
  refine ⟨?_, fun r hr => (hrlim r hr).le.trans ?_⟩
  · have hceil := Nat.ceil_lt_add_one (mul_nonneg hD (zero_le_one.trans hy))
    have hlen : (p.Rlist.length : ℝ) ≤ (⌈D * logLogSize lam⌉₊ : ℝ) := by exact_mod_cast hcard
    rw [add_mul, one_mul]
    linarith only [hlen, hceil, hy]
  · rw [add_mul, one_mul]
    linarith only [hy]

theorem eventually_Rlist_length_lt_nstar (hpc : Statements.lem_prime_counts) (hθ : 1 ≤ θ)
    (hα : 0 < α) (δ' : ℚ) :
    ∀ᶠ lam in atTop, (params α θ δ' lam).Rlist.length < (params α θ δ' lam).nstar := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  obtain ⟨C, _, hR⟩ := eventually_small_prime_bounds hpc hθ α δ'
  filter_upwards [hR, eventually_mul_logLogSize_pow_lt_rpow hα' C 1,
    eventually_nstar_bounds hα.le θ δ', tendsto_logSize.eventually_ge_atTop 1] with lam hR hC hn hx
  rw [pow_one] at hC
  exact Nat.cast_lt.mp (hR.1.trans_lt (hC.trans_le (by linarith only [hn.1, Real.rpow_nonneg (zero_le_one.trans hx) (α : ℝ)])))

theorem eventually_dimension_bounds (hpc : Statements.lem_prime_counts) (hθ : 1 ≤ θ)
    (hα : 0 < α) (δ' : ℚ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ lam in atTop, ∀ r ∈ (params α θ δ' lam).Rlist,
      logSize lam ^ (α : ℝ) ≤ ((params α θ δ' lam).n r : ℝ) ∧
        ((params α θ δ' lam).n r : ℝ) ≤ C * logSize lam ^ (α : ℝ) := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  let C : ℝ := 8 * (2 : ℝ) ^ (α : ℝ)
  refine ⟨2 * C, ?_, ?_⟩
  · dsimp [C]
    linarith only [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hα'.le]
  filter_upwards [eventually_Rlist_length_lt_nstar hpc hθ hα δ',
    eventually_nstar_bounds hα.le θ δ', tendsto_logSize.eventually_ge_atTop 1] with lam hcard hn hx
  intro r hr
  let p := params α θ δ' lam
  have hi : p.Rlist.idxOf r ≤ p.nstar := (List.idxOf_lt_length_of_mem hr).le.trans hcard.le
  have hni : (p.n r : ℝ) = (p.nstar : ℝ) + (p.Rlist.idxOf r : ℝ) := by rw [SchemeParams.n, Nat.cast_add]
  have hi' : (p.Rlist.idxOf r : ℝ) ≤ p.nstar := by exact_mod_cast hi
  have hn' : (p.nstar : ℝ) ≤ C * logSize lam ^ (α : ℝ) := hn.2
  have hxα := Real.rpow_nonneg (zero_le_one.trans hx) (α : ℝ)
  rw [hni]
  constructor
  · linarith only [hn.1, hxα, Nat.cast_nonneg (α := ℝ) (p.Rlist.idxOf r)]
  · linarith only [hi', hn']

end LevelledHE.Lib.Params

end
