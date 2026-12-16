module

public import LevelledHE.Lib.EfficiencyAlt.ParametersRounding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.Cast.Order

/-! Exact dyadic rounding for the second-version field parameters. The integer log ratio
and unary bounds are adapted from the first version's `ParametersRounding` module. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

private theorem cast_rat_eq_num_toNat_div_den (q : ℚ) (hq : 0 ≤ q) :
    (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
  have h : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq))
  rw [Rat.cast_def, h]

private theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * (n + 1) := by
  cases h : Nat.clog 2 n with
  | zero => rw [pow_zero]; omega
  | succ k =>
    have hk : 2 ^ k < n := Nat.pow_lt_of_lt_clog (by rw [h]; omega)
    rw [pow_succ]
    omega

private theorem nat_ceil_div (a b : ℕ) (hb : 0 < b) :
    ⌈(a : ℝ) / b⌉₊ = a ⌈/⌉ b := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hb', mul_comm]
    exact_mod_cast (ceilDiv_le_iff_le_mul hb).mp (le_rfl : a ⌈/⌉ b ≤ a ⌈/⌉ b)
  · rw [ceilDiv_le_iff_le_mul hb, mul_comm]
    exact_mod_cast (div_le_iff₀ hb').mp (Nat.le_ceil ((a : ℝ) / b))

/-- Ceiling division on unary inputs, including Lean's total division at zero. -/
theorem p1_unary_ceilDiv :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 ⌈/⌉ p.2) (encProd encUnary encUnary) encUnary := by
  simp only [Nat.ceilDiv_eq_add_pred_div]
  exact unary_div' (unary_sub' (unary_add' (fst _ _) (snd _ _)) (const 1)) (snd _ _)

private def logRatioParts (b a d : ℕ) : Bool × ℕ :=
  if d ≤ a then (false, Nat.clog b (a ⌈/⌉ d))
  else (true, Nat.log b (d / a))

private def signedLog (p : Bool × ℕ) : ℤ :=
  if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)

private theorem signedLog_logRatioParts (b a d : ℕ) (hd : 0 < d) :
    signedLog (logRatioParts b a d) = Int.clog b ((a : ℝ) / d) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  by_cases h : d ≤ a
  · have h' : 1 ≤ (a : ℝ) / d := (le_div_iff₀ hd').mpr (by simpa using h)
    rw [Int.clog_of_one_le_right _ h', nat_ceil_div a d hd]
    simp only [logRatioParts, h, ite_true, signedLog, Bool.false_eq_true, ite_false]
  · have h' : (a : ℝ) / d ≤ 1 := (div_le_iff₀ hd').mpr (by simpa using (Nat.le_of_not_ge h))
    rw [Int.clog_of_right_le_one _ h', inv_div, Nat.floor_div_eq_div]
    simp only [logRatioParts, h, ite_false, signedLog, ite_true]

private theorem int_clog_pow_left (x : ℝ) (hx : 0 < x) (q : ℕ) (hq : 0 < q) :
    Int.clog 2 x = Int.clog (2 ^ q) (x ^ q) := by
  have hb : 1 < (2 : ℕ) ^ q := one_lt_pow' (by decide) hq.ne'
  have hz (z : ℤ) : ((↑(2 ^ q : ℕ) : ℝ)) ^ z = ((2 : ℝ) ^ z) ^ q := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) q,
      ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have h (z : ℤ) : Int.clog 2 x ≤ z ↔ Int.clog (2 ^ q) (x ^ q) ≤ z := by
    rw [← Int.le_zpow_iff_clog_le (by decide : 1 < 2) hx,
      ← Int.le_zpow_iff_clog_le hb (pow_pos hx q), hz]
    exact (pow_le_pow_iff_left₀ hx.le (by positivity) hq.ne').symm
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

private theorem unary_logRatioParts (b : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => logRatioParts b p.1 p.2)
      (encProd encUnary encUnary) (encProd encBool encUnary) := by
  have hd := fst encUnary encUnary
  have hn := snd encUnary encUnary
  simpa only [Function.comp_apply, decide_eq_true_eq, logRatioParts] using
    (unary_le' hn hd).ite'
      ((const (encOut := encBool) false).prod ((unary_clog_const b).comp p1_unary_ceilDiv))
      ((const (encOut := encBool) true).prod ((unary_log_const b).comp (unary_div' hn hd)))

private theorem unary_signedLog :
    ComputableInPolyTime signedLog (encProd encBool encUnary) encIntBin :=
  intBin_signMagnitude' (fst _ _) (unary_to_binary.comp (snd _ _))

private theorem two_pow_logRatioParts_le (b a d : ℕ) (hb : 2 ≤ b) (ha : 0 < a)
    (hd : 0 < d) : 2 ^ (logRatioParts b a d).2 ≤ 2 * (a + 1) + d := by
  by_cases h : d ≤ a
  · simp only [logRatioParts, h, ite_true]
    have hceil := (ceilDiv_le_iff_le_mul hd).mpr (Nat.le_mul_of_pos_left a hd)
    have hclog : Nat.clog b (a ⌈/⌉ d) ≤ Nat.clog 2 a :=
      Nat.clog_le_of_le_pow (hceil.trans ((Nat.le_pow_clog (by decide) a).trans
        (Nat.pow_le_pow_left hb _)))
    exact ((Nat.pow_le_pow_right (by decide) hclog).trans (two_pow_clog_le a)).trans
      (Nat.le_add_right _ _)
  · simp only [logRatioParts, h, ite_false]
    have hdiv : 0 < d / a := Nat.div_pos (Nat.le_of_not_ge h) ha
    exact (Nat.pow_le_pow_left hb _).trans ((Nat.pow_log_le_self b hdiv.ne').trans
      ((Nat.div_le_self _ _).trans (Nat.le_add_left _ _)))

private def fieldNumerator (q r : ℕ) : ℕ := (max 1 r) ^ q

private def fieldDenominator (p q r n : ℕ) : ℕ :=
  (max 1 (r - 1)) ^ q * (max 1 n) ^ p

private def fieldLogParts (p q r n : ℕ) : Bool × ℕ :=
  if r < 2 then (false, 0)
  else logRatioParts (2 ^ q) (fieldNumerator q r) (fieldDenominator p q r n)

private theorem signedLog_fieldLogParts (p q r n : ℕ) (hq : 0 < q) (hn : 0 < n) :
    signedLog (fieldLogParts p q r n) =
      ⌈Real.logb 2 ((r : ℝ) / ((r : ℝ) - 1) * (n : ℝ) ^ (-((p : ℝ) / q)))⌉ := by
  by_cases hr : r < 2
  · have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with rfl | rfl <;> simp [fieldLogParts, signedLog]
  · have hr1 : 1 ≤ r := by omega
    have hrsub : 1 ≤ r - 1 := by omega
    have hr' : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hy : 0 < (r : ℝ) / ((r : ℝ) - 1) * (n : ℝ) ^ (-((p : ℝ) / q)) :=
      mul_pos (div_pos (by positivity) (sub_pos.mpr hr')) (Real.rpow_pos_of_pos hn' _)
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hp : ((r : ℝ) / ((r : ℝ) - 1) * (n : ℝ) ^ (-((p : ℝ) / q))) ^ q =
        ((r ^ q : ℕ) : ℝ) / ((((r - 1 : ℕ) ^ q * n ^ p : ℕ)) : ℝ) := by
      rw [mul_pow, div_pow, ← Real.rpow_mul_natCast hn'.le, neg_mul, div_mul_cancel₀ _ hq',
        Real.rpow_neg hn'.le, Real.rpow_natCast, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_pow, Nat.cast_sub hr1, Nat.cast_one, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    rw [fieldLogParts, ite_eq_right hr, signedLog_logRatioParts _ _ _ (by unfold fieldDenominator; positivity)]
    simp only [fieldNumerator, fieldDenominator, max_eq_right hr1, max_eq_right hrsub,
      max_eq_right (show 1 ≤ n from hn)]
    rw [← hp, ← int_clog_pow_left _ hy q hq, ← Real.ceil_logb_natCast hy.le]
    simp only [Nat.cast_ofNat]

private theorem unary_fieldNumerator (q : ℕ) :
    ComputableInPolyTime (fun a : ℕ × ℕ => fieldNumerator q a.1)
      (encProd encUnary encUnary) encUnary :=
  (unary_pow q).comp (unary_max' (const 1) (fst _ _))

private theorem unary_fieldDenominator (p q : ℕ) :
    ComputableInPolyTime (fun a : ℕ × ℕ => fieldDenominator p q a.1 a.2)
      (encProd encUnary encUnary) encUnary :=
  unary_mul' ((unary_pow q).comp (unary_max' (const 1) (unary_sub' (fst _ _) (const 1))))
    ((unary_pow p).comp (unary_max' (const 1) (snd _ _)))

private theorem unary_fieldLogParts (p q : ℕ) :
    ComputableInPolyTime (fun a : ℕ × ℕ => fieldLogParts p q a.1 a.2)
      (encProd encUnary encUnary) (encProd encBool encUnary) := by
  simpa only [fieldLogParts, decide_eq_true_eq, Function.comp_apply] using
    (unary_lt' (fst _ _) (const 2)).ite'
    (const (false, 0))
    ((unary_logRatioParts (2 ^ q)).comp ((unary_fieldNumerator q).prod (unary_fieldDenominator p q)))

/-- The integer exponent of the rounded replacement rate of field `r`. -/
@[no_expose] def fieldNoiseLog (δ : ℚ) (r n : ℕ) : ℤ :=
  signedLog (fieldLogParts δ.num.toNat δ.den r n)

theorem fieldNoiseLog_eq (δ : ℚ) (hδ : 0 ≤ δ) (r n : ℕ) (hn : 0 < n) :
    fieldNoiseLog δ r n =
      ⌈Real.logb 2 ((r : ℝ) / ((r : ℝ) - 1) * (n : ℝ) ^ (-(δ : ℝ)))⌉ := by
  rw [cast_rat_eq_num_toNat_div_den δ hδ]
  exact signedLog_fieldLogParts δ.num.toNat δ.den r n δ.pos hn

theorem unary_fieldNoiseLog (δ : ℚ) :
    ComputableInPolyTime (fun a : ℕ × ℕ => fieldNoiseLog δ a.1 a.2)
      (encProd encUnary encUnary) encIntBin :=
  unary_signedLog.comp (unary_fieldLogParts δ.num.toNat δ.den)

private theorem two_pow_fieldLogParts_le (p q r n : ℕ) (hq : 0 < q) :
    2 ^ (fieldLogParts p q r n).2 ≤
      2 * (fieldNumerator q r + 1) + fieldDenominator p q r n := by
  by_cases hr : r < 2
  · simp only [fieldLogParts, hr, ite_true, pow_zero]
    omega
  · simp only [fieldLogParts, ite_eq_right hr]
    exact two_pow_logRatioParts_le _ _ _
      (show (2 : ℕ) ^ 1 ≤ 2 ^ q from Nat.pow_le_pow_right (by decide) hq)
      (by unfold fieldNumerator; positivity) (by unfold fieldDenominator; positivity)

private theorem unary_fieldDyadic (δ : ℚ) :
    ComputableInPolyTime (fun a : ℕ × ℕ => 2 ^ (fieldLogParts δ.num.toNat δ.den a.1 a.2).2)
      (encProd encUnary encUnary) encUnary :=
  binary_to_unary_bounded (binary_two_pow.comp (unary_fieldLogParts δ.num.toNat δ.den).snd')
    (unary_add' (unary_mul' (const 2) (unary_add' (unary_fieldNumerator δ.den) (const 1)))
      (unary_fieldDenominator δ.num.toNat δ.den))
    (fun a => two_pow_fieldLogParts_le _ _ a.1 a.2 δ.pos)

private def weightNumerator (r n : ℕ) : ℕ :=
  2 * (4 * n + 1) * (if r = 0 then 1 else r - 1)

private def roundedScaledRatio (c d : ℕ) (p : Bool × ℕ) : ℕ :=
  if p.1 then c ⌈/⌉ (d * 2 ^ p.2) else (c * 2 ^ p.2) ⌈/⌉ d

private theorem roundedScaledRatio_eq (c d : ℕ) (p : Bool × ℕ) (hd : 0 < d) :
    roundedScaledRatio c d p = ⌈((c : ℝ) / d) * (2 : ℝ) ^ signedLog p⌉₊ := by
  obtain ⟨s, k⟩ := p
  cases s
  · change (c * 2 ^ k) ⌈/⌉ d = ⌈((c : ℝ) / d) * 2 ^ (k : ℤ)⌉₊
    rw [← nat_ceil_div _ _ hd, zpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_mul_div]
  · change c ⌈/⌉ (d * 2 ^ k) = ⌈((c : ℝ) / d) * 2 ^ (-(k : ℤ))⌉₊
    rw [← nat_ceil_div _ _ (by positivity), zpow_neg, zpow_natCast, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← div_eq_mul_inv, div_div]

/-- The per-field weight cap computed by ceiling division of natural numbers. -/
@[no_expose] def fieldNoiseWeight (δ : ℚ) (r n : ℕ) : ℕ :=
  roundedScaledRatio (weightNumerator r n) (max 1 r) (fieldLogParts δ.num.toNat δ.den r n)

private theorem weightRatio_eq (r n : ℕ) :
    (weightNumerator r n : ℝ) / (max 1 r : ℕ) =
      2 * (4 * (n : ℝ) + 1) * (1 - 1 / (r : ℝ)) := by
  cases r with
  | zero => simp [weightNumerator]
  | succ r =>
    have hr : (0 : ℝ) < (r + 1 : ℕ) := by positivity
    simp only [weightNumerator, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one,
      max_eq_right (Nat.succ_le_succ (Nat.zero_le r)), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
    push_cast at hr
    field_simp
    ring

theorem fieldNoiseWeight_eq (δ : ℚ) (r n : ℕ) :
    fieldNoiseWeight δ r n =
      ⌈2 * (4 * (n : ℝ) + 1) * (2 : ℝ) ^ fieldNoiseLog δ r n * (1 - 1 / (r : ℝ))⌉₊ := by
  rw [fieldNoiseWeight, roundedScaledRatio_eq _ _ _ (by positivity), weightRatio_eq]
  congr 1
  unfold fieldNoiseLog
  ring

theorem unary_fieldNoiseWeight (δ : ℚ) :
    ComputableInPolyTime (fun a : ℕ × ℕ => fieldNoiseWeight δ a.1 a.2)
      (encProd encUnary encUnary) encUnary := by
  have hr := fst encUnary encUnary
  have hn := snd encUnary encUnary
  have hcount := unary_mul' (const 2) (unary_add' (unary_mul' (const 4) hn) (const 1))
  have hfactor := (unary_decide_eq hr (const 0)).ite' (const 1) (unary_sub' hr (const 1))
  have hc := unary_mul' hcount hfactor
  have hd := unary_max' (const 1) hr
  have hp := unary_fieldLogParts δ.num.toNat δ.den
  have hpow := unary_fieldDyadic δ
  simpa only [fieldNoiseWeight, roundedScaledRatio, weightNumerator, decide_eq_true_eq, Function.comp_apply] using
    hp.fst'.ite' (p1_unary_ceilDiv.comp (hc.prod (unary_mul' hd hpow)))
    (p1_unary_ceilDiv.comp ((unary_mul' hc hpow).prod hd))

/-- Taking an integer ceiling before a second, square-root ceiling preserves the result. -/
theorem ceil_sqrt_ceil (x : ℝ) :
    ⌈Real.sqrt (⌈x⌉₊ : ℕ)⌉₊ = ⌈Real.sqrt x⌉₊ := by
  have h (k : ℕ) : ⌈Real.sqrt (⌈x⌉₊ : ℕ)⌉₊ ≤ k ↔ ⌈Real.sqrt x⌉₊ ≤ k := by
    rw [Nat.ceil_le, Nat.ceil_le, Real.sqrt_le_left (by positivity), Real.sqrt_le_left (by positivity),
      ← Nat.cast_pow, Nat.cast_le, Nat.ceil_le, Nat.cast_pow]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

/-- The exact ceiling of `sqrt (x / 20)`, on unary naturals. -/
theorem unary_ceil_sqrt_div_twenty :
    ComputableInPolyTime (fun x : ℕ => ⌈Real.sqrt ((x : ℝ) / 20)⌉₊) encUnary encUnary := by
  have h := unary_ceil_sqrt.comp (p1_unary_ceilDiv.comp (id'.prod (const 20)))
  exact h.of_enc_eq fun x => congrArg encUnary (by
    change ⌈Real.sqrt ((x : ℝ) / 20)⌉₊ = ⌈Real.sqrt ((x ⌈/⌉ 20 : ℕ) : ℝ)⌉₊
    rw [← nat_ceil_div _ _ (by decide), Nat.cast_ofNat, ceil_sqrt_ceil])

end LevelledHE.Lib.EfficiencyAlt

end
