module

public import LevelledHE.Lib.SEParams.Cutoff
public import LevelledHE.Lib.SEParams.PrimeProducts

@[expose] public section

namespace LevelledHE.Lib.SEParams

open SE

set_option maxHeartbeats 1000000

/-- A direct consequence of the larger dyadic comparison used for the dictionary. -/
theorem small_power_le_dyadic {u c k : ℕ} (hu : 512 ≤ u) (hc : c ≤ 2 ^ 88) (hk : k ≤ 14) :
    c * u ^ k ≤ 2 ^ u :=
  (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hk)).trans
    ((dictionary_cutoff_power u hu).le.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

/-- Elementary bounds on the CRT interval and the width of a canonical read. -/
theorem cutoff_crt_sizes (v : ℕ) (hv : 2 ^ 512 ≤ v) :
    let p := paramsAtV v
    let u := Nat.clog 2 v
    64 ≤ p.t ∧ 16 * u + 1 ≤ p.t ∧ p.t ≤ 2 ^ (4 * u) ∧
    p.ell + 1 ≤ 2 ^ (2 * u) ∧ p.Kstar < 2 ^ (7 * u) ∧
    2 ^ 16 ≤ p.y ∧ p.B ≤ p.y / 2 := by
  let p := paramsAtV v
  let u := Nat.clog 2 v
  obtain ⟨hu, hvle, -, huv⟩ := cutoff_scale_bounds v hv
  have hv4 : 4 ≤ v := by omega
  have hv1 : 1 ≤ v := by omega
  have ht : v ≤ p.t := by
    change v ≤ v ^ 4
    nth_rw 1 [← pow_one v]
    exact Nat.pow_le_pow_right hv1 (by decide)
  have htge : 16 * u + 1 ≤ p.t := huv.trans ht
  have ht64 : 64 ≤ p.t := by omega
  have htup : p.t ≤ 2 ^ (4 * u) := by
    rw [mul_comm 4, pow_mul]
    exact Nat.pow_le_pow_left hvle _
  have hvR : (4 : ℝ) ≤ v := by exact_mod_cast hv4
  have hell : 1 ≤ p.ell := (ell_pos_arity_atV hv1).1
  have hbase : 2 ≤ (v : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact hv4
  have hle : ((p.ell + 1 : ℕ) : ℝ) ≤ (v : ℝ) ^ (2 : ℕ) := by
    push_cast
    calc
      _ ≤ 2 * (v : ℝ) ^ (3 / 2 : ℝ) := by
        have hh := (ell_real_bounds v).2
        have h4 : (2 : ℝ) ≤ (v : ℝ) ^ (3 / 2 : ℝ) :=
          hbase.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        linarith
      _ ≤ (v : ℝ) ^ (3 / 2 : ℝ) * (v : ℝ) ^ (1 / 2 : ℝ) := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hbase
          (show 0 ≤ (v : ℝ) ^ (3 / 2 : ℝ) by positivity)
      _ = _ := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]
        norm_num
  have hellup : p.ell + 1 ≤ 2 ^ (2 * u) := by
    rw [mul_comm 2, pow_mul]
    exact (Nat.cast_le.mp (by exact_mod_cast hle : ((p.ell + 1 : ℕ) : ℝ) ≤ (v ^ 2 : ℕ))).trans
      (Nat.pow_le_pow_left hvle _)
  have hylo : 64 * p.ell * p.t ≤ p.y := Nat.le_pow_clog (by decide) _
  have harg : 1 < 64 * p.ell * p.t := by
    have hb := Nat.mul_le_mul (Nat.mul_le_mul_left 64 hell) ht64
    omega
  have hyhi : p.y < 2 * (64 * p.ell * p.t) := pow_clog_two_lt harg
  have hk : p.Kstar < 2 ^ (7 * u) := by
    change 2 * p.y < _
    calc
      _ < 2 ^ 8 * p.ell * p.t := by
        convert Nat.mul_lt_mul_of_pos_left hyhi (by decide : 0 < 2) using 1; ring
      _ ≤ 2 ^ 8 * 2 ^ (2 * u) * 2 ^ (4 * u) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : p.ell ≤ 2 ^ (2 * u))) htup
      _ ≤ _ := by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hty : 1024 ≤ p.t := by omega
  have hy16 : 2 ^ 16 ≤ p.y := by
    exact (by nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_left 64 hell) hty] :
      2 ^ 16 ≤ 64 * p.ell * p.t).trans hylo
  have hklog : Nat.clog 2 (p.Kstar + 1) ≤ p.t :=
    ((Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.succ_le_of_lt hk)).trans (by omega)
  have hB : p.B ≤ p.y / 2 := by
    change (p.ell + 1) * (4 * p.t + Nat.clog 2 (p.Kstar + 1)) ≤ p.y / 2
    have hh : (p.ell + 1) * (4 * p.t + Nat.clog 2 (p.Kstar + 1)) ≤ 32 * p.ell * p.t := by
      calc
        _ ≤ 2 * p.ell * (5 * p.t) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ _ := by nlinarith
    have hhalf : 32 * p.ell * p.t ≤ p.y / 2 := by
      have he : 64 * p.ell * p.t = 2 * (32 * p.ell * p.t) := by ring
      rw [he] at hylo
      omega
    exact hh.trans hhalf
  exact ⟨ht64, htge, htup, hellup, hk, hy16, hB⟩

/-- The small-prime interval and the canonical list length remain linear in `clog 2 v`. -/
theorem cutoff_small_prime_sizes (v : ℕ) (hv : 2 ^ 512 ≤ v) :
    let p := paramsAtV v
    let u := Nat.clog 2 v
    p.y' ≤ 128 * u ∧ p.Rlist.length < 128 * u := by
  let p := paramsAtV v
  let u := Nat.clog 2 v
  obtain ⟨hu, -, -, -⟩ := cutoff_scale_bounds v hv
  obtain ⟨-, -, -, hell, hk, -, -⟩ := cutoff_crt_sizes v hv
  have hT : p.T < 2 ^ (9 * u) := by
    change (p.ell + 1) * (p.Kstar - 2) < _
    rw [show 9 * u = 2 * u + 7 * u by omega, pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt hell
      ((Nat.sub_le _ _).trans_lt hk) (Nat.pow_pos (by decide))
  have hlog : Nat.clog 2 (p.T + 1) ≤ 9 * u :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.succ_le_of_lt hT)
  have hy : p.y' ≤ 128 * u := by
    change 2 ^ Nat.clog 2 (max (2 ^ 16) (2 * Nat.clog 2 (p.T + 1))) ≤ 128 * u
    by_cases h : 2 * Nat.clog 2 (p.T + 1) ≤ 2 ^ 16
    · rw [max_eq_left h, Nat.clog_pow _ _ (by decide)]
      omega
    · rw [max_eq_right (by omega : 2 ^ 16 ≤ 2 * Nat.clog 2 (p.T + 1))]
      have hhi := pow_clog_two_lt (show 1 < 2 * Nat.clog 2 (p.T + 1) by omega)
      omega
  exact ⟨hy, (Rlist_length_lt_y'_atV v).trans_le hy⟩

/-- The Part I decoder parameters obey the bounds used in the canonical precision and cap tests. -/
private theorem cutoff_height (v : ℕ) (hv : 2 ^ 512 ≤ v) :
    let p := paramsAtV v
    let u := Nat.clog 2 v
    p.Gamma + 1 ≤ 2 ^ 11 * u ^ 3 ∧ p.H ≤ 2 ^ (29 * u) := by
  let p := paramsAtV v
  let u := Nat.clog 2 v
  obtain ⟨hu, -, -, -⟩ := cutoff_scale_bounds v hv
  obtain ⟨ht64, -, htup, -, -, -, -⟩ := cutoff_crt_sizes v hv
  change 512 ≤ u at hu
  change 64 ≤ p.t at ht64
  change p.t ≤ 2 ^ (4 * u) at htup
  have hf : Nat.clog 2 (64 * (p.t + 1)) ≤ 5 * u := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    calc
      _ ≤ 2 ^ 7 * p.t := by omega
      _ ≤ 2 ^ 7 * 2 ^ (4 * u) := Nat.mul_le_mul_left _ htup
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hG : p.Gamma + 1 ≤ 2 ^ 11 * u ^ 3 := by
    change 9 * Nat.clog 2 (64 * (p.t + 1)) ^ 3 + 1 + 1 ≤ _
    have h := Nat.pow_le_pow_left hf 3
    rw [mul_pow] at h
    have h1 : 1 ≤ u ^ 3 := Nat.pow_pos (by omega)
    omega
  have hL : paramΛ p.t ≤ 2 ^ (8 * u + 5) := by
    change 16 * p.t ^ 2 + 1 ≤ _
    rw [pow_add, show 8 * u = 4 * u * 2 by omega, pow_mul]
    have h := Nat.pow_le_pow_left htup 2
    have h1 : 1 ≤ p.t ^ 2 := Nat.pow_pos (by omega)
    omega
  have hH : p.H ≤ 2 ^ (29 * u) := by
    change 1201 * p.t * paramΛ p.t ^ 3 * p.Gamma ≤ _
    have hnum : 2 ^ 37 * u ^ 3 ≤ 2 ^ u :=
      small_power_le_dyadic hu (by norm_num) (by decide)
    calc
      _ ≤ 2 ^ 11 * 2 ^ (4 * u) * (2 ^ (8 * u + 5)) ^ 3 * (2 ^ 11 * u ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide) htup)
          (Nat.pow_le_pow_left hL _)) (by omega)
      _ = 2 ^ (28 * u) * (2 ^ 37 * u ^ 3) := by
        rw [← mul_assoc, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
      _ ≤ _ := by
        simpa only [← pow_add, show 28 * u + u = 29 * u by omega] using
          Nat.mul_le_mul_left (2 ^ (28 * u)) hnum
  exact ⟨hG, hH⟩

/-- The dimensions of the canonical decoder and the logarithm of the sampler denominator. -/
theorem cutoff_decoder_sizes (v : ℕ) (hv : 2 ^ 512 ≤ v) :
    let p := paramsAtV v
    let u := Nat.clog 2 v
    p.Gamma + 1 ≤ 2 ^ 11 * u ^ 3 ∧ p.H ≤ 2 ^ (29 * u) ∧ p.A ≤ 37 * u := by
  let p := paramsAtV v
  let u := Nat.clog 2 v
  obtain ⟨hu, -, -, -⟩ := cutoff_scale_bounds v hv
  obtain ⟨-, -, -, -, hk, -, -⟩ := cutoff_crt_sizes v hv
  obtain ⟨-, hR⟩ := cutoff_small_prime_sizes v hv
  obtain ⟨hG, hH⟩ := cutoff_height v hv
  change 512 ≤ u at hu
  change p.Kstar < 2 ^ (7 * u) at hk
  change p.Rlist.length < 128 * u at hR
  change p.H ≤ 2 ^ (29 * u) at hH
  have hA : p.A ≤ 37 * u := by
    have hAe : p.A = Nat.clog 2 (2 ^ 18 * p.H * p.Kstar * p.Rlist.length) := by
      simp only [p, paramsAtV]
    rw [hAe]
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    have hnum : 2 ^ 25 * u ≤ 2 ^ u := by
      simpa only [pow_one] using small_power_le_dyadic hu (c := 2 ^ 25) (k := 1)
        (by norm_num) (by decide)
    calc
      2 ^ 18 * p.H * p.Kstar * p.Rlist.length ≤ 2 ^ 18 * 2 ^ (29 * u) * 2 ^ (7 * u) * (128 * u) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hH) hk.le) hR.le
      _ = 2 ^ (36 * u) * (2 ^ 25 * u) := by
        rw [← mul_assoc, show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add, ← pow_add, ← pow_add]
        rw [← mul_assoc, ← pow_add, show 18 + 29 * u + 7 * u + 7 = 36 * u + 25 by omega]
      _ ≤ 2 ^ (37 * u) := by
        calc
          _ ≤ 2 ^ (36 * u) * 2 ^ u := Nat.mul_le_mul_left _ hnum
          _ = _ := by rw [← pow_add, show 36 * u + u = 37 * u by omega]
  exact ⟨hG, hH, hA⟩

end LevelledHE.Lib.SEParams

end
