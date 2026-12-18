module

public import LevelledHE.Lib.SESecurity.Threshold
public import LevelledHE.Statements.lem_se_uniform_sampler
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open SE

private theorem two_rpow_mono {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  (Real.rpow_le_rpow_left_iff (by norm_num)).2 h

private theorem two_rpow_add (a b : ℝ) : (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ a * (2 : ℝ) ^ b :=
  Real.rpow_add (by norm_num) a b

private theorem inverse_Nstar {t : ℕ} (ht : 1 ≤ t) :
    1 / (Nstar t : ℝ) = (2 : ℝ) ^ (2 - 2 * (t : ℝ)) := by
  rw [Nstar, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    Nat.cast_sub (by omega : 2 ≤ 2 * t), Nat.cast_mul, Nat.cast_ofNat,
    show 2 - 2 * (t : ℝ) = -(2 * (t : ℝ) - 2) by ring,
    Real.rpow_neg (by positivity), one_div]

private theorem exp_neg_le_two_rpow_neg (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ (2 : ℝ) ^ (-x) := by
  have hlog : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr Real.exp_one_gt_two.le
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hlog hx]

theorem uniform_primeLoss_le (hUniform : LevelledHE.Statements.lem_se_uniform_sampler)
    (P : PrimeSampler) (hu : P.IsUniform) {v : ℕ} (hv : 4 ≤ v) :
    4 * P.delta (v ^ 4) + 2 * P.epsilon (v ^ 4) ≤ (2 : ℝ) ^ (3 - 11 * (v : ℝ) ^ 2) := by
  obtain ⟨Q, hQ, _, _, _, hbound, _⟩ := hUniform.2
  rw [hu.2.2.1.trans hQ.2.2.1.symm, hu.2.2.2.trans hQ.2.2.2.symm]
  exact (hbound v hv).2.2.2.2.2.1

/-- The computational term and the statistical terms of steps 4 and 5 of the
quantitative theorem, with the prime sampler's two errors kept explicit. -/
theorem security_loss_le (hUniform : LevelledHE.Statements.lem_se_uniform_sampler)
    (P : PrimeSampler) {v L : ℕ} {eta : ℝ} (hv : 4 ≤ v) (heta : 6 ≤ eta)
    (hetaUpper : eta ≤ (v : ℝ) ^ 2 + 1)
    (hU : (2 : ℝ) * (SE.paramsAtV v).U L ≤ (2 : ℝ) ^ (eta / 2)) :
    let p := SE.paramsAtV v
    let U := p.U L
    let stepLoss := (2 : ℝ) ^ (-eta) + 6 * (U - 1 : ℕ) * rangeDrawError p.t + 1 / (p.Nstar : ℝ)
    let loss := 2 * (setupError P p.t + U * rangeDrawError p.t) + 2 * U * stepLoss
    loss ≤ 4 * P.delta p.t + 2 * P.epsilon p.t + (2 : ℝ) ^ (-eta / 3) ∧
      (P.IsUniform → loss ≤ (2 : ℝ) ^ (-eta / 3)) := by
  let p := SE.paramsAtV v
  let t := p.t
  let T : ℝ := t
  let U := p.U L
  let u : ℝ := U
  let V : ℝ := v
  let r := rangeDrawError t
  let s := (2 : ℝ) ^ (-eta / 2)
  let q := (2 : ℝ) ^ (-eta / 2 - 3)
  let primeLoss := 4 * P.delta t + 2 * P.epsilon t
  let loss : ℝ := 2 * (setupError P t + u * r) +
    2 * u * ((2 : ℝ) ^ (-eta) + 6 * (U - 1 : ℕ) * r + 1 / (p.Nstar : ℝ))
  change loss ≤ primeLoss + (2 : ℝ) ^ (-eta / 3) ∧
      (P.IsUniform → loss ≤ (2 : ℝ) ^ (-eta / 3))
  have ht : 1 ≤ t := Nat.one_le_pow _ _ (by omega)
  have hV : 4 ≤ V := by
    change (4 : ℝ) ≤ v
    exact_mod_cast hv
  have hT : T = V ^ 4 := by simp [T, t, p, SE.paramsAtV, V]
  have hVSquare : 16 ≤ V ^ 2 := by nlinarith only [hV, sq_nonneg (V - 4)]
  have hTsquare : 16 * V ^ 2 ≤ T := by
    have h := mul_le_mul_of_nonneg_left hVSquare (show 0 ≤ V ^ 2 by positivity)
    rw [hT]
    nlinarith only [h]
  have hTbig : 16 ≤ T := by linarith only [hTsquare, hVSquare]
  have hTT : 16 * T ≤ T ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hTbig (show 0 ≤ T by positivity)
    nlinarith only [h]
  change eta ≤ V ^ 2 + 1 at hetaUpper
  have hEtaT : eta ≤ T := by linarith only [hTsquare, hetaUpper, hVSquare]
  have hr : r = (2 : ℝ) ^ (-(T ^ 2)) := rfl
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hn : 1 / (p.Nstar : ℝ) = (2 : ℝ) ^ (2 - 2 * T) := inverse_Nstar ht
  have hU' : 2 * u ≤ (2 : ℝ) ^ (eta / 2) := hU
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hqeq : 8 * q = s := by
    dsimp only [q, s]
    rw [sub_eq_add_neg, two_rpow_add]
    have hconstant : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
      rw [Real.rpow_neg (by positivity), show (3 : ℝ) = (3 : ℕ) from rfl, Real.rpow_natCast]
      norm_num
    rw [hconstant]
    ring
  have hcomp : 2 * u * (2 : ℝ) ^ (-eta) ≤ s := by
    calc
      _ ≤ (2 : ℝ) ^ (eta / 2) * (2 : ℝ) ^ (-eta) :=
        mul_le_mul_of_nonneg_right hU' (by positivity)
      _ = s := by rw [← two_rpow_add, show eta / 2 + -eta = -eta / 2 by ring]
  have hunit : 2 * Real.exp (-2 * T ^ 2) ≤ q := by
    calc
      _ ≤ 2 * (2 : ℝ) ^ (-(2 * T ^ 2)) := by
        rw [show -2 * T ^ 2 = -(2 * T ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left (exp_neg_le_two_rpow_neg _ (by positivity)) (by norm_num)
      _ = (2 : ℝ) ^ (1 + -(2 * T ^ 2)) := by rw [two_rpow_add, Real.rpow_one]
      _ ≤ q := two_rpow_mono (by linarith only [hTT, hEtaT, hTbig])
  have hview : 2 * u * r ≤ q := by
    calc
      _ ≤ (2 : ℝ) ^ (eta / 2) * (2 : ℝ) ^ (-(T ^ 2)) := by
        rw [hr]
        exact mul_le_mul_of_nonneg_right hU' (by positivity)
      _ = (2 : ℝ) ^ (eta / 2 - T ^ 2) := by rw [sub_eq_add_neg, two_rpow_add]
      _ ≤ q := two_rpow_mono (by linarith only [hTT, hEtaT, hTbig])
  have hstep : 2 * u * (6 * (U - 1 : ℕ) * r) ≤ 3 * q := by
    have hUsub : ((U - 1 : ℕ) : ℝ) ≤ u := by
      change ((U - 1 : ℕ) : ℝ) ≤ (U : ℝ)
      exact_mod_cast Nat.sub_le U 1
    have hu2 : (2 * u) ^ 2 ≤ (2 : ℝ) ^ eta := by
      have he := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * u) hU' 2
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (eta / 2)), ← Real.rpow_mul (by positivity),
        show eta / 2 * ((2 : ℕ) : ℝ) = eta by norm_num] at he
      exact he
    calc
      _ ≤ 3 * (2 * u) ^ 2 * r := by
        rw [show 3 * (2 * u) ^ 2 * r = 2 * u * (6 * u * r) by ring]
        gcongr
      _ ≤ 3 * ((2 : ℝ) ^ eta) * r := by gcongr
      _ = 3 * (2 : ℝ) ^ (eta - T ^ 2) := by rw [hr, sub_eq_add_neg, two_rpow_add]; ring
      _ ≤ 3 * q := mul_le_mul_of_nonneg_left (two_rpow_mono (by
        linarith only [hTT, hEtaT, hTbig])) (by norm_num)
  have hallow : 2 * u * (1 / (p.Nstar : ℝ)) ≤ q := by
    calc
      _ ≤ (2 : ℝ) ^ (eta / 2) * (2 : ℝ) ^ (2 - 2 * T) := by
        rw [hn]
        exact mul_le_mul_of_nonneg_right hU' (by positivity)
      _ = (2 : ℝ) ^ (eta / 2 + (2 - 2 * T)) := (two_rpow_add _ _).symm
      _ ≤ q := two_rpow_mono (by linarith only [hEtaT, hTbig])
  have hexpand : loss = primeLoss + 2 * Real.exp (-2 * T ^ 2) +
      2 * u * r + 2 * u * (2 : ℝ) ^ (-eta) + 2 * u * (6 * (U - 1 : ℕ) * r) +
      2 * u * (1 / (p.Nstar : ℝ)) := by
    dsimp only [loss, primeLoss, setupError, PrimeSampler.dummyBound, T]
    ring
  have htotal : loss ≤ primeLoss + s + 6 * q := by
    rw [hexpand]
    linarith only [hunit, hview, hcomp, hstep, hallow]
  have hfinal : 2 * s ≤ (2 : ℝ) ^ (-eta / 3) := by
    calc
      _ = (2 : ℝ) ^ (1 + -eta / 2) := by rw [two_rpow_add, Real.rpow_one]
      _ ≤ _ := two_rpow_mono (by linarith only [heta])
  constructor
  · linarith only [htotal, hfinal, hqeq, hq]
  · intro hu
    have hp : primeLoss ≤ q :=
      (uniform_primeLoss_le hUniform P hu hv).trans (two_rpow_mono (show
        3 - 11 * V ^ 2 ≤ -eta / 2 - 3 by linarith only [hetaUpper, hVSquare]))
    linarith only [htotal, hp, hqeq, hfinal, hq]

end LevelledHE.Lib.SESecurity

end
