module

public import LevelledHE.Statements.thm_se_security_quant
public import LevelledHE.Statements.lem_se_instance
public import LevelledHE.Lib.SEParams.Scale
import LevelledHE.Lib.Efficiency.SizeBounds
import LevelledHE.Lib.Reductions.Decay
import LevelledHE.Lib.Reductions.Paillier

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Crypto Filter SE

theorem logLam_cutoff_iff {V lam : ℕ} (hV : 0 < V) :
    V ≤ logLam lam ↔ 2 ^ (V - 1) - 1 ≤ lam := by
  have hpred : V ≤ logLam lam ↔ V - 1 < logLam lam := by omega
  rw [hpred, logLam, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
  have hpos : 0 < (2 : ℕ) ^ (V - 1) := by positivity
  omega

theorem eventually_logLam_ge (v : ℕ) : ∀ᶠ lam : ℕ in atTop, v ≤ logLam lam := by
  by_cases hv : v = 0
  · subst v
    exact Filter.Eventually.of_forall (fun _ => Nat.zero_le _)
  · have h : ∀ᶠ lam : ℕ in atTop, (2 : ℕ) ^ (v - 1) - 1 ≤ lam := eventually_ge_atTop _
    exact h.mono fun _ hl => (logLam_cutoff_iff (Nat.pos_of_ne_zero hv)).mpr hl

/-- The paper's real cutoff ensures the margin needed for the fixed interpreter. -/
theorem interpreter_margin (hInstance : LevelledHE.Statements.lem_se_instance)
    {ε : ℝ} (hε : 2 / 3 < ε) {cD v : ℕ} (_hcD : 1 ≤ cD) (hv : 2 ≤ v)
    (hcut : ⌈(128 * cD : ℝ) ^ (2 / (3 * ε - 2))⌉₊ ≤ v) :
    ((128 * cD * v : ℕ) : ℝ) ≤ seddhExponent ε (SE.paramsAtV v).ell := by
  have he : 0 < 3 * ε / 2 - 1 := by linarith
  have hpow : (128 * cD : ℝ) ^ (2 / (3 * ε - 2)) ≤ (v : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hcut)
  have hm := Real.rpow_le_rpow (by positivity) hpow he.le
  have he' : 2 / (3 * ε - 2) * (3 * ε / 2 - 1) = 1 := by
    calc
      _ = 2 * (3 * ε / 2 - 1) / (3 * ε - 2) := by ring
      _ = 1 := (div_eq_iff (by linarith : 3 * ε - 2 ≠ 0)).mpr (by ring)
  rw [← Real.rpow_mul (by positivity), he', Real.rpow_one] at hm
  calc
    ((128 * cD * v : ℕ) : ℝ) ≤ (v : ℝ) ^ (3 * ε / 2 - 1) * (v : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ = (v : ℝ) ^ (3 * ε / 2 - 1) * (v : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (v : ℝ) ^ (3 * ε / 2) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < v), sub_add_cancel]
    _ ≤ _ := (hInstance v hv).2.2.2.2.2.1 ε (by linarith)

theorem hardness_scale_le_square_add_one {ε : ℝ} (hε : ε ≤ 1) {v : ℕ} (hv : 1 ≤ v) :
    seddhExponent ε (SE.paramsAtV v).ell ≤ (v : ℝ) ^ 2 + 1 := by
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hEll := SEParams.ell_real_bounds v
  have hEll1 : 1 ≤ ((SE.paramsAtV v).ell : ℝ) :=
    (Real.one_le_rpow hvR (by norm_num)).trans hEll.1
  have hpow : (v : ℝ) ^ (3 / 2 : ℝ) ≤ (v : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hvR (by norm_num)
  calc
    seddhExponent ε (SE.paramsAtV v).ell ≤ ((SE.paramsAtV v).ell : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hEll1 hε
    _ = ((SE.paramsAtV v).ell : ℝ) := Real.rpow_one _
    _ ≤ (v : ℝ) ^ 2 + 1 := hEll.2.trans (by linarith only [hpow])

theorem hardness_margin_eventually_iff (hInstance : LevelledHE.Statements.lem_se_instance)
    (ε : ℝ) (_hε : 0 < ε) (_hε' : ε < 1) :
    (∀ cD : ℕ, 1 ≤ cD → ∀ᶠ lam : ℕ in atTop,
      ((128 * cD * logLam lam : ℕ) : ℝ) ≤ seddhExponent ε (SE.params lam).ell) ↔ 2 / 3 < ε := by
  constructor
  · intro h
    by_contra! hsmall
    have hbad : ∀ᶠ lam : ℕ in atTop, False := by
      filter_upwards [h 1 le_rfl, eventually_logLam_ge 2] with lam hm hv
      let v := logLam lam
      let ell := (SE.paramsAtV v).ell
      have hvR : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
      have hEll := SEParams.ell_real_bounds v
      have hEll1 : 1 ≤ (ell : ℝ) := (Real.one_le_rpow hvR (by norm_num)).trans hEll.1
      have hsq : (ell : ℝ) ^ (2 : ℕ) < ((v : ℝ) + 1) ^ (3 : ℕ) := by
        exact_mod_cast (hInstance v hv).2.1
      have hroot := Real.rpow_lt_rpow (show 0 ≤ (ell : ℝ) ^ (2 : ℕ) by positivity) hsq
        (show (0 : ℝ) < 1 / 3 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)] at hroot
      norm_num at hroot
      have heta : seddhExponent ε ell < (v : ℝ) + 1 :=
        (Real.rpow_le_rpow_of_exponent_le hEll1 hsmall).trans_lt hroot
      change ((128 * 1 * v : ℕ) : ℝ) ≤ seddhExponent ε ell at hm
      push_cast at hm
      linarith only [hm, heta, hvR]
    exact Filter.eventually_const.mp hbad
  · intro hlarge cD hcD
    let V := max 2 ⌈(128 * cD : ℝ) ^ (2 / (3 * ε - 2))⌉₊
    filter_upwards [eventually_logLam_ge V] with lam hv
    exact interpreter_margin hInstance hlarge hcD ((le_max_left _ _).trans hv)
      ((le_max_right _ _).trans hv)

private theorem polynomial_exponent_nonneg (R : ℕ → ℕ) (hlam : ∀ lam, lam ≤ R lam)
    {K j : ℝ} (hK : 1 ≤ K) (hR : ∀ lam, (R lam : ℝ) ≤ K * ((lam : ℝ) + 2) ^ j) : 0 ≤ j := by
  by_contra! hj
  obtain ⟨lam, hlt⟩ := exists_nat_gt K
  have hbase : 1 ≤ (lam : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) lam]
  have hpow : ((lam : ℝ) + 2) ^ j ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase hj.le
  have hLam : (lam : ℝ) ≤ R lam := by exact_mod_cast hlam lam
  nlinarith [mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ K), hR lam]

theorem polynomial_R_le_two_pow (R : ℕ → ℕ) (hlam : ∀ lam, lam ≤ R lam)
    {K j : ℝ} (hK : 1 ≤ K) (hR : ∀ lam, (R lam : ℝ) ≤ K * ((lam : ℝ) + 2) ^ j) (lam : ℕ) :
    let cD := (max 1 (⌈j⌉ + ⌈Real.logb 2 K⌉) : ℤ).toNat
    R lam ≤ 2 ^ (cD * logLam lam) := by
  let a := ⌈j⌉
  let b := ⌈Real.logb 2 K⌉
  let v := logLam lam
  let cD := (max 1 (a + b)).toNat
  change R lam ≤ 2 ^ (cD * v)
  have hj := polynomial_exponent_nonneg R hlam hK hR
  have ha : 0 ≤ a := Int.ceil_nonneg hj
  have hb : 0 ≤ b := Int.ceil_nonneg (Real.logb_nonneg (by norm_num) hK)
  have hab : a.toNat + b.toNat ≤ cD := by
    change a.toNat + b.toNat ≤ (max 1 (a + b)).toNat
    rw [← Int.toNat_add ha hb]
    exact Int.toNat_le_toNat (le_max_right _ _)
  have haC : (a.toNat : ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg ha
  have hbC : (b.toNat : ℝ) = b := by exact_mod_cast Int.toNat_of_nonneg hb
  have hKle : K ≤ (2 : ℝ) ^ b.toNat := by
    rw [← Real.rpow_natCast, hbC, ← Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
    exact Int.le_ceil _
  have hL : ((lam : ℝ) + 2) ^ j ≤ (2 : ℝ) ^ (a.toNat * v) := by
    have hlamR : (lam : ℝ) + 2 ≤ (2 : ℝ) ^ v := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (lam + 2)
    calc
      ((lam : ℝ) + 2) ^ j ≤ ((lam : ℝ) + 2) ^ (a.toNat : ℝ) := by
        rw [haC]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) lam]) (Int.le_ceil _)
      _ ≤ ((2 : ℝ) ^ v) ^ a.toNat := by
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) hlamR _
      _ = (2 : ℝ) ^ (a.toNat * v) := by rw [← pow_mul, Nat.mul_comm]
  have hV := Efficiency.logLam_pos lam
  have hsize : b.toNat + a.toNat * v ≤ cD * v := by
    calc
      _ ≤ b.toNat * v + a.toNat * v := by gcongr; exact Nat.le_mul_of_pos_right _ hV
      _ = (a.toNat + b.toNat) * v := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hab
  have hh : (R lam : ℝ) ≤ (2 : ℝ) ^ (cD * v) := by
    calc
      (R lam : ℝ) ≤ K * ((lam : ℝ) + 2) ^ j := hR lam
      _ ≤ (2 : ℝ) ^ b.toNat * (2 : ℝ) ^ (a.toNat * v) :=
        mul_le_mul hKle hL (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ (cD * v) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) hsize
  exact_mod_cast hh

theorem negligible_exponential_residual (hInstance : LevelledHE.Statements.lem_se_instance)
    {ε : ℝ} (hε : 2 / 3 < ε) (hε' : ε < 1) :
    Negligible (fun lam => Real.toNNReal ((2 : ℝ) ^ (-seddhExponent ε (SE.params lam).ell / 3))) := by
  have hneg : Negligible
      (fun lam => Real.toNNReal ((2 : ℝ) ^ (-(seddhExponent ε (SE.params lam).ell / 3)))) := by
    apply Lib.Reductions.negligible_rpow_neg_of_eventually_mul_logb_le (by norm_num)
    intro C
    obtain ⟨k, hk⟩ := exists_nat_ge (max 1 C)
    have hk1 : 1 ≤ k := by exact_mod_cast ((le_max_left 1 C).trans hk)
    have hkC : C ≤ k := (le_max_right 1 C).trans hk
    have hmargin := (hardness_margin_eventually_iff hInstance ε (by linarith) hε').mpr hε k hk1
    filter_upwards [hmargin, eventually_ge_atTop 1] with lam hmar hlam
    have hlog := Lib.Reductions.logb_le_logLam (show 0 < lam by omega)
    have hlog0 : 0 ≤ Real.logb 2 (lam : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hlam)
    have h := (mul_le_mul_of_nonneg_right hkC hlog0).trans
      (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (k : ℝ)))
    push_cast at hmar
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ (logLam lam : ℝ) by positivity)]
  simpa only [neg_div] using hneg

end LevelledHE.Lib.SESecurity

end
