module

public import LevelledHE.Defs.Levelled
public import Cslib.Crypto.Negligible
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import LevelledHE.Sanity.Width
import LevelledHE.Lib.Params.Growth

/-! Numerical and asymptotic bounds for the levelled correctness theorem. -/

@[expose] public section

namespace LevelledHE.Lib.Correct

open Cslib Cslib.Crypto LevelledHE Filter Asymptotics
open scoped NNReal

/-- The factor of the correctness bound that depends only on the security parameter and template. -/
noncomputable def correctnessBound (S : LevelledSetup) (lam : ℕ) : ℝ :=
  (2 * (S.prm lam).Gamma + 4) * Real.exp (-8 * (logLam lam : ℝ) ^ 2)

theorem correctnessBound_nonneg (S : LevelledSetup) (lam : ℕ) :
    0 ≤ correctnessBound S lam := by
  unfold correctnessBound
  positivity

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  simpa only [sub_eq_add_neg, show (2 : ℝ) + -1 = 1 by norm_num] using
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)

/-- The exponential lane errors and the KeyGen dummy-key probability admit the paper's bound. -/
theorem dummy_add_lanes_le (S : LevelledSetup) (lam L : ℕ) :
    2 * (L + 1) * ((S.prm lam).Gamma + 1) * Real.exp (-8 * (logLam lam : ℝ) ^ 2) +
        (2 ^ L * Real.exp (-(nuL lam L : ℝ) / 50) + Real.exp (-((S.prm lam).nu : ℝ) / 4)) ≤
      (L + 1) * correctnessBound S lam := by
  have hnL : 4096 * (L + logLam lam ^ 2 + 1) ≤ nuL lam L :=
    Nat.le_pow_clog (by norm_num) _
  have hn : 4096 * (logLam lam ^ 2 + 1) ≤ (S.prm lam).nu :=
    Nat.le_pow_clog (by norm_num) _
  have hnLr : (4096 : ℝ) * (L + (logLam lam : ℝ) ^ 2 + 1) ≤ nuL lam L := by
    exact_mod_cast hnL
  have hnr : (4096 : ℝ) * ((logLam lam : ℝ) ^ 2 + 1) ≤ (S.prm lam).nu := by
    exact_mod_cast hn
  let v : ℝ := logLam lam
  have hL : Real.log 2 * (L : ℝ) ≤ L := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right log_two_le_one (Nat.cast_nonneg L)
  have h1 : 2 ^ L * Real.exp (-(nuL lam L : ℝ) / 50) ≤ Real.exp (-8 * v ^ 2) := by
    calc
      2 ^ L * Real.exp (-(nuL lam L : ℝ) / 50) =
          Real.exp (Real.log 2 * L - (nuL lam L : ℝ) / 50) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-8 * v ^ 2) := Real.exp_le_exp.mpr (by
        dsimp only [v]
        nlinarith only [hnLr, hL, sq_nonneg (logLam lam : ℝ), Nat.cast_nonneg (α := ℝ) L])
  have h2 : Real.exp (-((S.prm lam).nu : ℝ) / 4) ≤ Real.exp (-8 * v ^ 2) :=
    Real.exp_le_exp.mpr (by dsimp only [v]; nlinarith only [hnr, sq_nonneg (logLam lam : ℝ)])
  change 2 * (L + 1) * ((S.prm lam).Gamma + 1) * Real.exp (-8 * v ^ 2) + _ ≤
    (L + 1) * correctnessBound S lam
  calc
    _ ≤ 2 * (L + 1) * ((S.prm lam).Gamma + 1) * Real.exp (-8 * v ^ 2) +
        (Real.exp (-8 * v ^ 2) + Real.exp (-8 * v ^ 2)) := by gcongr
    _ ≤ _ := by
      unfold correctnessBound
      change _ ≤ (L + 1) * ((2 * (S.prm lam).Gamma + 4) * Real.exp (-8 * v ^ 2))
      have h : 0 ≤ (L : ℝ) * Real.exp (-8 * v ^ 2) := by positivity
      nlinarith only [h]

private theorem tendsto_logb_natCast : Tendsto (fun lam : ℕ => Real.logb 2 (lam : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop

private theorem logb_le_logLam (lam : ℕ) (hlam : 0 < lam) :
    Real.logb 2 (lam : ℝ) ≤ (logLam lam : ℝ) := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hlam), Real.rpow_natCast]
  exact_mod_cast (show lam ≤ 2 ^ logLam lam from
    (Nat.le_add_right lam 2).trans (Nat.le_pow_clog (by norm_num) _))

/-- Absorb the polyloglog prefactor into the exponential. The eventual bound takes
the base-two exponent constant to be one. -/
theorem correctnessBound_eventually_le (S : LevelledSetup)
    (hGamma : (fun lam : ℕ => ((((S.prm lam).Gamma + 1) *
        Nat.clog 2 (B0 (S.tp lam) + 1) : ℕ) : ℝ)) =O[atTop]
      (fun lam => Real.logb 2 (logLam lam : ℝ) ^ 4)) :
    ∀ᶠ lam : ℕ in atTop, correctnessBound S lam ≤
      (2 : ℝ) ^ (-(Real.logb 2 (lam : ℝ) ^ 2)) := by
  let lg : ℕ → ℝ := fun lam => Real.logb 2 (lam : ℝ)
  have hcompV : (fun lam => Real.logb 2 (logLam lam : ℝ) ^ 4) =O[atTop]
      (fun lam => Real.logb 2 (lg lam) ^ 4) := by
    refine Lib.Params.isBigO_of_eventually_le_mul (C := 16) (by norm_num) ?_
    filter_upwards [Lib.Params.logLam_bounds, tendsto_logb_natCast.eventually_ge_atTop 2]
      with lam hv hlarge
    change 2 ≤ lg lam at hlarge
    have hv₁ : (1 : ℝ) ≤ logLam lam := by exact_mod_cast Lib.Params.one_le_logLam lam
    have hpos : 0 < lg lam := by linarith
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (zero_lt_one.trans_le hv₁) hv.2
    change Real.logb 2 (logLam lam : ℝ) ≤ Real.logb 2 (2 * lg lam) at hmono
    rw [Real.logb_mul (by norm_num) hpos.ne', Real.logb_self_eq_one (by norm_num)] at hmono
    have hlog : 1 ≤ Real.logb 2 (lg lam) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hlarge
      simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
    have hlv := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hv₁
    refine ⟨pow_nonneg hlv _, ?_⟩
    calc
      Real.logb 2 (logLam lam : ℝ) ^ 4 ≤ (2 * Real.logb 2 (lg lam)) ^ 4 :=
        pow_le_pow_left₀ hlv (by linarith) 4
      _ = 16 * Real.logb 2 (lg lam) ^ 4 := by ring
  have hcomp : (fun lam => Real.logb 2 (lg lam) ^ 4) =O[atTop] lg :=
    (Real.isLittleO_pow_logb_id_atTop (b := 2) (n := 4)).isBigO.comp_tendsto tendsto_logb_natCast
  obtain ⟨K, hK⟩ := isBigO_iff.mp ((hGamma.trans hcompV).trans hcomp)
  filter_upwards [hK, tendsto_logb_natCast.eventually (eventually_ge_atTop K),
    tendsto_logb_natCast.eventually (eventually_ge_atTop (1 : ℝ)), eventually_gt_atTop 0] with
      lam hKN hKl hlg hlam
  change K ≤ lg lam at hKl
  change 1 ≤ lg lam at hlg
  have hlg0 : 0 ≤ lg lam := zero_le_one.trans hlg
  have hB : 1 ≤ Nat.clog 2 (B0 (S.tp lam) + 1) :=
    Nat.clog_pos (by decide) (by unfold B0; omega)
  have hlamGamma : ((S.prm lam).Gamma : ℝ) ≤ (lg lam) ^ 2 := by
    calc
      ((S.prm lam).Gamma : ℝ) ≤ ((((S.prm lam).Gamma + 1) *
          Nat.clog 2 (B0 (S.tp lam) + 1) : ℕ) : ℝ) := by
        exact_mod_cast ((Nat.le_succ (S.prm lam).Gamma).trans (Nat.le_mul_of_pos_right _ hB))
      _ ≤ K * lg lam := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
          abs_of_nonneg hlg0] using hKN
      _ ≤ (lg lam) ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hKl hlg0
  have hlg2 : 1 ≤ (lg lam) ^ 2 := by nlinarith only [hlg, sq_nonneg (lg lam - 1)]
  have hquad : 2 * ((S.prm lam).Gamma : ℝ) + 4 ≤ Real.exp (6 * (lg lam) ^ 2) := by
    linarith only [hlamGamma, hlg2, Real.add_one_le_exp (6 * (lg lam) ^ 2)]
  have hv : (lg lam) ^ 2 ≤ (logLam lam : ℝ) ^ 2 :=
    pow_le_pow_left₀ hlg0 (logb_le_logLam lam hlam) 2
  calc
    correctnessBound S lam ≤ Real.exp (6 * (lg lam) ^ 2) * Real.exp (-8 * (logLam lam : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hquad (Real.exp_pos _).le
    _ ≤ (2 : ℝ) ^ (-(lg lam ^ 2)) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos (by norm_num)]
      exact Real.exp_le_exp.mpr (by
        have hs := mul_le_mul_of_nonneg_right log_two_le_one (sq_nonneg (lg lam))
        linarith only [hv, hs, sq_nonneg (lg lam)])

/-- In the nonnegative reals, a base-two log-square bound is negligible. -/
private theorem negligible_of_eventually_le_logb_sq {ε : ℕ → ℝ≥0}
    (hε : ∀ᶠ lam : ℕ in atTop, (ε lam : ℝ) ≤ (2 : ℝ) ^ (-(Real.logb 2 (lam : ℝ) ^ 2))) :
    Negligible ε := by
  rw [negligible_iff]
  intro k δ hδ
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hevent : ∀ᶠ lam : ℕ in atTop, (lam : ℝ≥0) ^ k * ε lam < δ := by
    filter_upwards [hε, tendsto_logb_natCast.eventually (eventually_ge_atTop ((k : ℝ) + 1)),
      tendsto_logb_natCast.eventually (eventually_gt_atTop (-Real.logb 2 (δ : ℝ))),
      eventually_gt_atTop 0] with lam hεlam hk hδlam hlam
    let x := Real.logb 2 (lam : ℝ)
    change (k : ℝ) + 1 ≤ x at hk
    change -Real.logb 2 (δ : ℝ) < x at hδlam
    have hx : 0 ≤ x := (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1).trans hk
    have hpow : (lam : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * x) := by
      rw [show (lam : ℝ) = (2 : ℝ) ^ x from
        (Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hlam)).symm]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ x), ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    apply NNReal.coe_lt_coe.mp
    push_cast
    calc
      (lam : ℝ) ^ k * (ε lam : ℝ) ≤ (lam : ℝ) ^ k * (2 : ℝ) ^ (-(x ^ 2)) :=
        mul_le_mul_of_nonneg_left hεlam (by positivity)
      _ = (2 : ℝ) ^ ((k : ℝ) * x - x ^ 2) := by
        rw [hpow, ← Real.rpow_add (by norm_num), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-x) := (Real.rpow_le_rpow_left_iff (by norm_num)).2 (by
        have hh := mul_le_mul_of_nonneg_right hk hx
        nlinarith only [hh])
      _ < δ := (Real.lt_logb_iff_rpow_lt (by norm_num) hδr).1 (by linarith only [hδlam])
  exact Filter.eventually_atTop.mp hevent

/-- Multiplication by a polynomially bounded depth factor preserves the negligible error bound. -/
theorem negligible_of_le_correctnessBound (S : LevelledSetup) {ε : ℕ → ℝ≥0}
    (hdecay : ∀ᶠ lam : ℕ in atTop, correctnessBound S lam ≤
      (2 : ℝ) ^ (-(Real.logb 2 (lam : ℝ) ^ 2)))
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L)
    (hε : ∀ lam, (ε lam : ℝ) ≤ (L lam + 1) * correctnessBound S lam) :
    Negligible ε := by
  have hnn : Negligible (fun lam => Real.toNNReal (correctnessBound S lam)) := by
    apply negligible_of_eventually_le_logb_sq
    filter_upwards [hdecay] with lam h
    simpa only [Real.coe_toNNReal _ (correctnessBound_nonneg S lam)] using h
  have hpoly := hL.add (PolynomiallyBounded.const 1)
  refine negligible_of_le (hnn.polynomiallyBounded_mul hpoly) fun lam => NNReal.coe_le_coe.mp ?_
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, Pi.add_apply,
    Nat.cast_add, Nat.cast_one,
    Real.coe_toNNReal _ (correctnessBound_nonneg S lam)] using hε lam

/-- The absolute width estimate implies the width clause of levelled correctness. -/
theorem width_isBigO (S : LevelledSetup) (hθ : 1 ≤ S.theta) :
    (fun lam : ℕ => ((4 * (S.prm lam).t * (S.prm lam).nu : ℕ) : ℝ)) =O[atTop]
      (fun lam : ℕ => Real.logb 2 (lam : ℝ) ^ ((S.theta : ℝ) + 2)) := by
  obtain ⟨lam₀, hwidth⟩ := Sanity.Width.width_bound S.alpha S.theta S.delta' hθ
  refine isBigO_iff.mpr ⟨65536, eventually_atTop.mpr ⟨lam₀, fun lam hlam => ?_⟩⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
  exact (hwidth lam hlam).1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end LevelledHE.Lib.Correct

end
