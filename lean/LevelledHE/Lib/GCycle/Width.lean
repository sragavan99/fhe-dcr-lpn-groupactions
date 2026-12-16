module

public import LevelledHE.Statements.lem_g_closed_efficiency
public import LevelledHE.Lib.Params.Growth

@[expose] public section

namespace LevelledHE.Lib.GCycle

open G Cslib Filter

theorem width_subpolynomial {width : ℕ → ℕ} {B K : ℝ} (hB : 0 < B) (hK : 0 < K)
    (hwidth : ∀ᶠ lam : ℕ in atTop,
      (width lam : ℝ) ≤ B * (Real.logb 2 lam) ^ (K * Real.sqrt (Real.logb 2 (Real.logb 2 lam)))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ lam : ℕ in atTop, (width lam : ℝ) ≤ (lam : ℝ) ^ ε := by
  intro ε hε
  let l := Lib.Params.logSize
  let ll := Lib.Params.logLogSize
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have halg := Lib.Params.eventually_mul_logLogSize_pow_lt_rpow (s := 1) zero_lt_one
    (2 * K / ε) 2
  have hconst := Lib.Params.tendsto_logSize.eventually_ge_atTop (2 * Real.log B / (ε * Real.log 2))
  filter_upwards [hwidth, halg, hconst, Lib.Params.tendsto_logSize.eventually_gt_atTop 0,
    Lib.Params.tendsto_logLogSize.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℕ)] with
      lam hw ha hc hl hll hlam
  refine hw.trans ?_
  have hnat : (0 : ℝ) < lam := by exact_mod_cast hlam
  change B * l lam ^ (K * Real.sqrt (ll lam)) ≤ _
  rw [← Real.log_le_log_iff (mul_pos hB (Real.rpow_pos_of_pos hl _))
    (Real.rpow_pos_of_pos hnat _), Real.log_mul hB.ne' (Real.rpow_pos_of_pos hl _).ne',
    Real.log_rpow hl, Real.log_rpow hnat]
  have hlog (x : ℝ) : Real.log x = Real.logb 2 x * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ hlog2.ne']
  rw [hlog (l lam), hlog (lam : ℝ)]
  change Real.log B + K * Real.sqrt (ll lam) * (ll lam * Real.log 2) ≤
    ε * (l lam * Real.log 2)
  have hroot : Real.sqrt (ll lam) ≤ ll lam := Real.sqrt_le_self_iff.mpr (Or.inr hll)
  have hfirst : K * Real.sqrt (ll lam) * (ll lam * Real.log 2) ≤
      (ε / 2 * l lam) * Real.log 2 := by
    calc
      _ ≤ K * ll lam * (ll lam * Real.log 2) := by gcongr
      _ = K * ll lam ^ 2 * Real.log 2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hlog2.le
        rw [Real.rpow_one, div_mul_eq_mul_div] at ha
        have hh := (div_lt_iff₀ hε).mp ha
        linarith only [hh]
  have hsecond := (div_le_iff₀ (mul_pos hε hlog2)).mp hc
  linarith only [hfirst, hsecond]

theorem polynomiallyBounded_of_subpoly {width : ℕ → ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ lam : ℕ in atTop, (width lam : ℝ) ≤ (lam : ℝ) ^ ε) :
    PolynomiallyBounded width := by
  refine ⟨1, (h 1 zero_lt_one).mono fun lam h => ?_⟩
  simpa only [pow_one] using Nat.cast_le.mp (by simpa only [Real.rpow_one] using h)

end LevelledHE.Lib.GCycle

end
