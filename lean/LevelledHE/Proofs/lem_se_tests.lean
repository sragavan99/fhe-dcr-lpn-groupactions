module

public import LevelledHE.Statements.lem_se_tests
public import LevelledHE.Lib.SEParams.TestDegree
public import LevelledHE.Lib.SESecurity.Threshold

@[expose] public section

namespace LevelledHE

open SE Lib.SEParams
set_option exponentiation.threshold 1024

private theorem precision_at_cutoff (v : ℕ) (hv : 2 ^ 512 ≤ v) :
    let p := paramsAtV v
    (p.Gamma + 1) * Nat.clog 2 (p.B0 + 1) + Nat.clog 2 (p.J + p.Kstar ^ 2 + 2) + 6 ≤
      2 * p.t - 2 := by
  let p := paramsAtV v
  let u := Nat.clog 2 v
  obtain ⟨hu, -, hbelow, hlarge⟩ := cutoff_scale_bounds v hv
  obtain ⟨-, -, -, -, hk, hy, -⟩ := cutoff_crt_sizes v hv
  obtain ⟨hGamma, -, -⟩ := cutoff_decoder_sizes v hv
  have hJ : p.J ≤ 2 ^ v := cutoff_dictionary v hv
  change 512 ≤ u at hu
  change 2 ^ (u - 1) < v at hbelow
  change 16 * u + 1 ≤ v at hlarge
  change p.Kstar < 2 ^ (7 * u) at hk
  change 2 ^ 16 ≤ p.y at hy
  change p.Gamma + 1 ≤ 2 ^ 11 * u ^ 3 at hGamma
  have hk5 : 5 ≤ p.Kstar := by
    change 5 ≤ 2 * p.y
    omega
  have hB : Nat.clog 2 (p.B0 + 1) ≤ 8 * u := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    change 16 * (p.Kstar + 4) + 1 ≤ _
    calc
      _ ≤ 32 * p.Kstar := by omega
      _ ≤ 2 ^ 5 * 2 ^ (7 * u) := Nat.mul_le_mul_left _ hk.le
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hG : (p.Gamma + 1) * Nat.clog 2 (p.B0 + 1) < v := by
    calc
      _ ≤ (2 ^ 11 * u ^ 3) * (8 * u) := Nat.mul_le_mul hGamma hB
      _ ≤ 2 ^ 15 * u ^ 4 := by
        have h : (2 ^ 11 * u ^ 3) * (8 * u) = 2 ^ 14 * u ^ 4 := by ring
        rw [h]
        exact Nat.mul_le_mul_right _ (by decide)
      _ < 2 ^ (u - 1) := precision_cutoff_power u hu
      _ < _ := hbelow
  have hJlog : Nat.clog 2 (p.J + p.Kstar ^ 2 + 2) ≤ v + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    have hk₂ : p.Kstar ^ 2 ≤ 2 ^ (14 * u) := by
      convert Nat.pow_le_pow_left hk.le 2 using 1
      rw [← pow_mul, show 7 * u * 2 = 14 * u by omega]
    have hk2 : p.Kstar ^ 2 + 2 ≤ 2 ^ v := by
      have h : 2 ≤ 2 ^ (14 * u) :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ 14 * u by omega)
      have h' : 2 ^ (14 * u + 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at h'
      omega
    rw [show (2 : ℕ) ^ (v + 1) = 2 ^ v * 2 by rw [pow_succ]]
    omega
  have ht : 2 * v + 7 ≤ 2 * p.t - 2 := by
    have h : 2 * v ≤ p.t := by
      change 2 * v ≤ v ^ 4
      rw [pow_succ', mul_comm 2 v]
      apply Nat.mul_le_mul_left
      have := Nat.pow_le_pow_left (show 2 ≤ v by omega) 3
      omega
    omega
  change (p.Gamma + 1) * Nat.clog 2 (p.B0 + 1) + Nat.clog 2 (p.J + p.Kstar ^ 2 + 2) + 6 ≤ 2 * p.t - 2
  omega

private theorem caps_at_cutoff (v : ℕ) (hv : 2 ^ 512 ≤ v) :
    let p := paramsAtV v
    4096 * (3 * p.H * p.Kstar * p.Rlist.length * p.ell) < 2 ^ (p.t ^ 2) := by
  let p := paramsAtV v
  let u := Nat.clog 2 v
  obtain ⟨hu, -, -, -⟩ := cutoff_scale_bounds v hv
  obtain ⟨-, ht, -, hell, hk, -, -⟩ := cutoff_crt_sizes v hv
  obtain ⟨-, hR⟩ := cutoff_small_prime_sizes v hv
  obtain ⟨-, hH, -⟩ := cutoff_decoder_sizes v hv
  change 512 ≤ u at hu
  change 16 * u + 1 ≤ p.t at ht
  change p.ell + 1 ≤ 2 ^ (2 * u) at hell
  change p.Kstar < 2 ^ (7 * u) at hk
  change p.Rlist.length < 128 * u at hR
  change p.H ≤ 2 ^ (29 * u) at hH
  have hR' : p.Rlist.length ≤ 2 ^ u := hR.le.trans (by
    simpa only [pow_one] using small_power_le_dyadic hu (c := 128) (k := 1)
      (by norm_num) (by decide))
  have htex : 39 * u + 14 < p.t ^ 2 := by
    have h := Nat.mul_le_mul_left p.t (show 4 ≤ p.t by omega)
    rw [← pow_two] at h
    omega
  change 4096 * (3 * p.H * p.Kstar * p.Rlist.length * p.ell) < _
  calc
    _ = 12288 * p.H * p.Kstar * p.Rlist.length * p.ell := by ring
    _ ≤ 2 ^ 14 * 2 ^ (29 * u) * 2 ^ (7 * u) * 2 ^ u * 2 ^ (2 * u) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hH) hk.le) hR')
        (by omega)
    _ = 2 ^ (39 * u + 14) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    _ < _ := Nat.pow_lt_pow_right (by decide) htex

private theorem all_tests_at_cutoff (v : ℕ) (hv : 2 ^ 512 ≤ v) : SetupTestsOn (paramsAtV v) := by
  let p := paramsAtV v
  let u := Nat.clog 2 v
  obtain ⟨ht64, ht, -, -, hk, hy, hB⟩ := cutoff_crt_sizes v hv
  change 64 ≤ p.t at ht64
  change 16 * u + 1 ≤ p.t at ht
  change p.Kstar < 2 ^ (7 * u) at hk
  have hk' : p.Kstar < 2 ^ (p.t - 1) :=
    hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hw₁ : p.Kstar < p.Nstar := by
    change p.Kstar < 2 ^ (2 * p.t - 2)
    exact hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hw₂ : 8 * p.Kstar < p.Nstar ^ 2 := by
    change 8 * p.Kstar < (2 ^ (2 * p.t - 2)) ^ 2
    calc
      _ < 2 ^ (7 * u + 3) := by
        rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide, mul_comm 8]
        exact Nat.mul_lt_mul_of_pos_right hk (by decide)
      _ ≤ _ := by
        rw [show ((2 : ℕ) ^ (2 * p.t - 2)) ^ 2 = 2 ^ ((2 * p.t - 2) * 2) by rw [pow_mul]]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨ht64, hk', crt_prime_product_atV v hy hB, small_prime_product_atV v,
    (ell_pos_arity_atV (show 1 ≤ v by omega)).2, cutoff_dictionary v hv,
    ⟨hw₁, hw₂⟩, precision_at_cutoff v hv, caps_at_cutoff v hv⟩

/-- Abstract the cutoff in the arithmetic argument so Lean can compare the cutoff definitions
without evaluating the closed exponent. -/
private def cutoffAt (V : ℕ) : ℕ := 2 ^ (V - 1) - 1

private theorem tests_from_scale (V : ℕ) (hV : 0 < V)
    (h : ∀ v, V ≤ v → SetupTestsOn (paramsAtV v)) :
    (∀ lam : ℕ, cutoffAt V ≤ lam ↔ V ≤ logLam lam) ∧
    (∀ lam : ℕ, cutoffAt V ≤ lam → SE.SetupTests lam) ∧
    {lam : ℕ | ¬ SE.SetupTests lam}.Finite := by
  have hscale (lam : ℕ) : cutoffAt V ≤ lam ↔ V ≤ logLam lam :=
    (Lib.SESecurity.logLam_cutoff_iff (lam := lam) hV).symm
  have hpass (lam : ℕ) (hlam : cutoffAt V ≤ lam) : SE.SetupTests lam :=
    h (logLam lam) ((hscale lam).mp hlam)
  refine ⟨hscale, hpass, (Set.finite_Iio (cutoffAt V)).subset ?_⟩
  intro lam hbad
  exact lt_of_not_ge fun hge => hbad (hpass lam hge)

theorem lem_se_tests : Statements.lem_se_tests :=
  tests_from_scale (2 ^ 512) (Nat.pow_pos (by decide : 0 < (2 : ℕ))) all_tests_at_cutoff

end LevelledHE

end
