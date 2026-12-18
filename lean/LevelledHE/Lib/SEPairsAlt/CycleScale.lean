module

public import LevelledHE.Lib.SESecurity.Threshold
import LevelledHE.Proofs.lem_se_instance
import LevelledHE.Lib.SEParams.Canonical
import LevelledHE.Lib.Efficiency.SizeBounds

@[expose] public section

namespace LevelledHE.Lib.SEPairsAlt

open Cslib Cslib.Crypto Filter

theorem cycle_v_le_ell_rpow (lam : ℕ) :
    ((SE.params lam).v : ℝ) ≤ ((SE.params lam).ell : ℝ) ^ ((2 : ℝ) / 3) := by
  let v := (SE.params lam).v
  let ell := (SE.params lam).ell
  have h := (Lib.SEParams.ell_real_bounds v).1
  change (v : ℝ) ^ (3 / 2 : ℝ) ≤ (ell : ℝ) at h
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (v : ℝ) ^ (3 / 2 : ℝ)) h
    (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at hr
  exact hr

theorem cycle_polynomial_scale (size : ℕ → ℕ) (hsize : PolynomiallyBounded size) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ lam : ℕ in atTop,
      let p := SE.params lam
      (size lam : ℝ) ≤ (2 : ℝ) ^ (c * (p.v : ℝ)) ∧
        (2 : ℝ) ^ (c * (p.v : ℝ)) ≤ (2 : ℝ) ^ (c * (p.ell : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨K, k, hK⟩ := polynomiallyBounded_iff_le.mp hsize
  refine ⟨(K + k : ℕ), by positivity, Eventually.of_forall fun lam => ?_⟩
  let p := SE.params lam
  have hpow : lam + 1 ≤ 2 ^ p.v := (Nat.le_add_right _ 1).trans (Nat.le_pow_clog (by decide) _)
  have hv : 0 < p.v := Lib.Efficiency.logLam_pos lam
  have hnat : size lam ≤ 2 ^ ((K + k) * p.v) := by
    calc
      size lam ≤ K * (lam + 1) ^ k := hK lam
      _ ≤ 2 ^ K * (2 ^ p.v) ^ k := Nat.mul_le_mul
        (Nat.lt_pow_self (by decide)).le (Nat.pow_le_pow_left hpow k)
      _ = 2 ^ (K + p.v * k) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        rw [Nat.add_mul, Nat.mul_comm k]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hv) _)
  constructor
  · rw [← Nat.cast_mul, Real.rpow_natCast]
    exact_mod_cast hnat
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (cycle_v_le_ell_rpow lam) (by positivity))

theorem cycle_marked_size {ε : ℝ} (hε : 2 / 3 < ε) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ lam : ℕ in atTop,
      let p := SE.params lam
      (2 : ℝ) ^ (c * (p.ell : ℝ) ^ ((2 : ℝ) / 3)) ≤ (2 : ℝ) ^ SE.seddhExponent ε p.ell := by
  let a : ℝ := ε - 2 / 3
  have ha : 0 < a := sub_pos.mpr hε
  let L : ℕ := ⌈c ^ a⁻¹⌉₊
  have hEll : ∀ᶠ lam : ℕ in atTop, L ≤ (SE.params lam).ell := by
    let V := max 2 ⌈(L : ℝ) ^ (2 / 3 : ℝ)⌉₊
    filter_upwards [Lib.SESecurity.eventually_logLam_ge V] with lam hv
    exact (lem_se_instance (logLam lam) ((le_max_left _ _).trans hv)).2.2.2.2.2.2
      L ((le_max_right _ _).trans hv)
  filter_upwards [hEll] with lam hL
  let ell : ℝ := (SE.params lam).ell
  have hpow : c ^ a⁻¹ ≤ ell := (Nat.le_ceil _).trans (Nat.cast_le.mpr hL)
  have hscale := Real.rpow_le_rpow (by positivity : 0 ≤ c ^ a⁻¹) hpow ha.le
  rw [← Real.rpow_mul hc, inv_mul_cancel₀ ha.ne', Real.rpow_one] at hscale
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    c * ell ^ (2 / 3 : ℝ) ≤ ell ^ a * ell ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = ell ^ ε := by
      have hell : 0 < ell := by
        exact Nat.cast_pos.mpr (Lib.SEParams.ell_pos_arity_atV (Lib.Efficiency.logLam_pos lam)).1
      rw [← Real.rpow_add hell, show a + 2 / 3 = ε by unfold a; ring]

end LevelledHE.Lib.SEPairsAlt

end
