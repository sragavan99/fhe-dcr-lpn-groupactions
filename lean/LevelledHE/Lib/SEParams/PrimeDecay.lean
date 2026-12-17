module

public import LevelledHE.Lib.SEParams.PrimeRetry
public import LevelledHE.Lib.SEParams.Scale
public import LevelledHE.Lib.FHE.CycleDecay
public import LevelledHE.Lib.Reductions.Paillier
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Cslib.Foundations.Data.Nat.Asymptotics
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

@[expose] public section

namespace LevelledHE.Lib.SEParams

open Cslib Cslib.Crypto Filter
open scoped Topology

/-- A fixed natural polynomial is eventually bounded by half of the square root of `2^t`. -/
theorem eventually_polynomial_le_half_pow (G : Polynomial ℕ) :
    ∀ᶠ t : ℕ in atTop, ((G.eval t : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) / 2 - 1) := by
  obtain ⟨c, d, hG⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval G)
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (Nat.eventually_mul_pow_le_pow (2 * c * 4 ^ d) d (by decide : 1 < (2 : ℕ)))
  refine eventually_atTop.mpr ⟨2 * max m 1, fun t ht => ?_⟩
  let k := t / 2
  have hk : max m 1 ≤ k := by dsimp [k]; omega
  have htk : t + 1 ≤ 4 * k := by
    have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
    dsimp [k] at *
    omega
  have hG' : 2 * G.eval t ≤ 2 ^ k := by
    calc
      _ ≤ 2 * (c * (t + 1) ^ d) := Nat.mul_le_mul_left _ (hG t)
      _ ≤ 2 * (c * (4 * k) ^ d) := by gcongr
      _ = (2 * c * 4 ^ d) * k ^ d := by rw [mul_pow]; ring
      _ ≤ _ := hm k ((le_max_left _ _).trans hk)
  have hG'' : (2 : ℝ) * G.eval t ≤ (2 : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hG'
  have hk' : (k : ℝ) ≤ (t : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show k * 2 ≤ t from Nat.div_mul_le_self t 2)
  have hr := hG''.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hk')
  rw [Real.rpow_sub (by norm_num), Real.rpow_one, le_div_iff₀ (by norm_num), mul_comm]
  exact hr

/-- The polynomial bound entails the size condition in the safe-prime cutoff. -/
theorem eventually_polynomial_le_pow_sub_three (G : Polynomial ℕ) :
    ∀ᶠ t : ℕ in atTop, G.eval t ≤ 2 ^ (t - 3) := by
  filter_upwards [eventually_polynomial_le_half_pow G, eventually_ge_atTop 4] with t h ht
  have h3 : 3 ≤ t := by omega
  apply (@Nat.cast_le ℝ _ _ _ _ _ _).mp
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_sub h3]
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
    have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht
    linarith))

/-- The square-log loss estimate from Part I controls every eventual bound by `2^(-v^2)`. -/
theorem negligible_of_eventually_fourth_bound (f : ℕ → ℝ)
    (hf : ∀ᶠ v : ℕ in atTop, f (v ^ 4) ≤ (2 : ℝ) ^ (- (v : ℝ) ^ 2)) :
    Negligible (fun lam => Real.toNNReal (f (SE.params lam).t)) := by
  have ht : Tendsto logLam atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [Lib.Reductions.tendsto_logb_two_nat.eventually_ge_atTop (m : ℝ),
      eventually_gt_atTop 0] with lam hm hlam
    exact_mod_cast hm.trans (Lib.Reductions.logb_le_logLam hlam)
  have hf' := ht.eventually hf
  apply negligible_of_eventually_le Lib.FHE.negligible_two_rpow_cycle_logSquare
  filter_upwards [hf', Lib.Reductions.tendsto_logb_two_nat.eventually_ge_atTop 0,
    eventually_gt_atTop 0] with lam hf hlog hlam
  apply Real.toNNReal_mono
  change f (logLam lam ^ 4) ≤ _
  apply hf.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hv := Lib.Reductions.logb_le_logLam hlam
  nlinarith only [pow_le_pow_left₀ hlog hv 2, sq_nonneg (Real.logb 2 (lam : ℝ))]

/-- Compare exponential and base-two failure bounds by comparing their real exponents. -/
theorem exp_neg_mul_le_two_rpow {a b x : ℝ} (hx : 0 ≤ x)
    (h : b * Real.log 2 ≤ a) : Real.exp (-a * x) ≤ (2 : ℝ) ^ (-b * x) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right h hx; linarith)

/-- The advertised prime-run failure probability is negligible at the canonical scale. -/
theorem prime_failure_negligible :
    Negligible (fun lam => Real.toNNReal (SE.primeFailureBound (SE.params lam).t)) := by
  apply negligible_of_eventually_fourth_bound
  apply Eventually.of_forall
  intro v
  rw [failureBound_fourth]
  simpa only [neg_mul, one_mul] using
    (exp_neg_mul_le_two_rpow (x := (v : ℝ) ^ 2) (b := 1) (a := 8)
      (by positivity) (by linarith [Real.log_two_lt_d9]))

/-- Safe-prime atoms decay like `2^(-t/2)` once the polynomial is dominated by the proposal range. -/
theorem safe_atom_negligible (G : Polynomial ℕ) :
    Negligible (fun lam => Real.toNNReal (SE.safePrimeAtomBound G (SE.params lam).t)) := by
  apply negligible_of_eventually_fourth_bound
  obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_polynomial_le_half_pow G)
  refine eventually_atTop.mpr ⟨max m 2, fun v hv => ?_⟩
  have hv2 := (le_max_right m 2).trans hv
  have hvm := (le_max_left m 2).trans hv
  have hvNat : v ≤ v ^ 4 := by
    simpa only [pow_succ', mul_one] using Nat.mul_le_mul_left v
      (show 1 ≤ v ^ 3 from Nat.pow_pos (by omega))
  have hpow : (2 : ℝ) ≤ v := by exact_mod_cast hv2
  unfold SE.safePrimeAtomBound
  calc
    _ ≤ (2 : ℝ) ^ (((v ^ 4 : ℕ) : ℝ) / 2 - 1) *
        (2 : ℝ) ^ (1 - ((v ^ 4 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (hm _ (hvm.trans hvNat)) (by positivity)
    _ = (2 : ℝ) ^ (-((v ^ 4 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num)]
      ring_nf
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      nlinarith only [sq_nonneg ((v : ℝ) ^ 2 - 2),
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hpow 2]

end LevelledHE.Lib.SEParams

end
