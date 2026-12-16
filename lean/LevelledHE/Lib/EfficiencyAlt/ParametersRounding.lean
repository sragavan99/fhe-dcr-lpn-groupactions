module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.Cast.Order

/-! Exact polynomial-time rounding operations for the parameter table. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

private theorem cast_rat_eq_num_toNat_div_den (q : ℚ) (hq : 0 ≤ q) :
    (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
  have h : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq))
  rw [Rat.cast_def, h]

/-- A fixed nonnegative rational-power ceiling has a unary polynomial-time certificate. -/
theorem unary_ceil_rat_rpow (q : ℚ) (hq : 0 ≤ q) :
    ComputableInPolyTime (fun n : ℕ => ⌈(n : ℝ) ^ (q : ℝ)⌉₊) encUnary encUnary := by
  rw [cast_rat_eq_num_toNat_div_den q hq]
  exact unary_ceil_rpow q.num.toNat q.den q.den_ne_zero

/-- The ceiling of the square root, from unary to unary. -/
theorem unary_ceil_sqrt :
    ComputableInPolyTime (fun n : ℕ => ⌈Real.sqrt (n : ℝ)⌉₊) encUnary encUnary := by
  simpa only [Real.sqrt_eq_rpow, Nat.cast_one, Nat.cast_ofNat] using
    (unary_ceil_rpow 1 2 (by decide))

private theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * (n + 1) := by
  cases h : Nat.clog 2 n with
  | zero => rw [pow_zero]; omega
  | succ k =>
    have hk : 2 ^ k < n := Nat.pow_lt_of_lt_clog (by rw [h]; omega)
    rw [pow_succ]
    omega

/-- Rounding up to the next power of two stays polynomial-time on unary inputs. -/
theorem unary_two_pow_clog_two :
    ComputableInPolyTime (fun n : ℕ => 2 ^ Nat.clog 2 n) encUnary encUnary := by
  exact binary_to_unary_bounded
    (binary_two_pow.comp (binary_clog_two.comp unary_to_binary))
    (unary_mul' (const 2) (unary_add' id' (const 1))) two_pow_clog_le

private theorem nat_ceil_div (a b : ℕ) (hb : 0 < b) :
    ⌈(a : ℝ) / b⌉₊ = a ⌈/⌉ b := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hb', mul_comm]
    exact_mod_cast (ceilDiv_le_iff_le_mul hb).mp (le_rfl : a ⌈/⌉ b ≤ a ⌈/⌉ b)
  · rw [ceilDiv_le_iff_le_mul hb, mul_comm]
    exact_mod_cast (div_le_iff₀ hb').mp (Nat.le_ceil ((a : ℝ) / b))

private theorem unary_ceil_div :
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
      ((const (encOut := encBool) false).prod ((unary_clog_const b).comp unary_ceil_div))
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

private def scaleDyadic (c : ℕ) (p : Bool × ℕ) : ℕ :=
  if p.1 then c ⌈/⌉ (2 ^ p.2) else c * 2 ^ p.2

private theorem scaleDyadic_eq (c : ℕ) (p : Bool × ℕ) :
    scaleDyadic c p = ⌈(c : ℝ) * (2 : ℝ) ^ signedLog p⌉₊ := by
  obtain ⟨s, k⟩ := p
  cases s
  · change c * 2 ^ k = ⌈(c : ℝ) * 2 ^ (k : ℤ)⌉₊
    simpa only [zpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.ceil_natCast (R := ℝ) (c * 2 ^ k)).symm
  · change c ⌈/⌉ 2 ^ k = ⌈(c : ℝ) * 2 ^ (-(k : ℤ))⌉₊
    simpa only [zpow_neg, zpow_natCast, ← div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat] using
      (nat_ceil_div c (2 ^ k) (by positivity)).symm

private def noiseBase (n : ℕ) : ℕ := 2 * (2 + Nat.clog 2 (8 * n))

private def noiseNumerator (q n : ℕ) : ℕ := noiseBase (max 1 n) ^ q

private def noiseDenominator (p n : ℕ) : ℕ := (max 1 n) ^ p

private def noiseLogParts (p q n : ℕ) : Bool × ℕ :=
  logRatioParts (2 ^ q) (noiseNumerator q n) (noiseDenominator p n)

private theorem signedLog_noiseLogParts (p q n : ℕ) (hq : 0 < q) (hn : 0 < n) :
    signedLog (noiseLogParts p q n) =
      ⌈Real.logb 2 (2 * (2 + Nat.clog 2 (8 * n)) * (n : ℝ) ^ (-((p : ℝ) / q)))⌉ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 < (noiseBase n : ℝ) * (n : ℝ) ^ (-((p : ℝ) / q)) :=
    mul_pos (Nat.cast_pos.mpr (by unfold noiseBase; positivity)) (Real.rpow_pos_of_pos hn' _)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hp : ((noiseBase n : ℝ) * (n : ℝ) ^ (-((p : ℝ) / q))) ^ q =
      ((noiseBase n ^ q : ℕ) : ℝ) / ((n ^ p : ℕ) : ℝ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hn'.le, neg_mul, div_mul_cancel₀ _ hq',
      Real.rpow_neg hn'.le, Real.rpow_natCast, Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv]
  rw [noiseLogParts, signedLog_logRatioParts _ _ _ (by unfold noiseDenominator; positivity)]
  simp only [noiseNumerator, noiseDenominator, max_eq_right (show 1 ≤ n from hn)]
  rw [← hp, ← int_clog_pow_left _ hy q hq, ← Real.ceil_logb_natCast hy.le]
  simp only [noiseBase, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul]

private theorem unary_noiseBase : ComputableInPolyTime noiseBase encUnary encUnary := by
  unfold noiseBase
  have hlog := (unary_clog_const 2).comp (unary_mul' (const 8) id')
  exact unary_mul' (const 2) (unary_add' (const 2) hlog)

private theorem unary_noiseNumerator (q : ℕ) :
    ComputableInPolyTime (noiseNumerator q) encUnary encUnary :=
  (unary_pow q).comp (unary_noiseBase.comp (unary_max' (const 1) id'))

private theorem unary_noiseDenominator (p : ℕ) :
    ComputableInPolyTime (noiseDenominator p) encUnary encUnary :=
  (unary_pow p).comp (unary_max' (const 1) id')

private theorem unary_noiseLogParts (p q : ℕ) :
    ComputableInPolyTime (noiseLogParts p q) encUnary (encProd encBool encUnary) :=
  (unary_logRatioParts (2 ^ q)).comp ((unary_noiseNumerator q).prod (unary_noiseDenominator p))

/-- Integer replacement-rate exponent, computed by comparing powers of two to a rational ratio. -/
@[no_expose] def noiseLog (δ : ℚ) (n : ℕ) : ℤ :=
  signedLog (noiseLogParts δ.num.toNat δ.den n)

theorem noiseLog_eq (δ : ℚ) (hδ : 0 ≤ δ) (n : ℕ) (hn : 0 < n) :
    noiseLog δ n = ⌈Real.logb 2 (2 * (2 + Nat.clog 2 (8 * n)) * (n : ℝ) ^ (-(δ : ℝ)))⌉ := by
  rw [cast_rat_eq_num_toNat_div_den δ hδ]
  exact signedLog_noiseLogParts δ.num.toNat δ.den n δ.pos hn

theorem unary_noiseLog (δ : ℚ) : ComputableInPolyTime (noiseLog δ) encUnary encIntBin :=
  unary_signedLog.comp (unary_noiseLogParts δ.num.toNat δ.den)

/-- The per-prime contribution to the weight cap, with the real dyadic ceiling evaluated exactly. -/
@[no_expose] def noiseWeight (δ : ℚ) (n : ℕ) : ℕ :=
  scaleDyadic (4 * (4 * n + 1)) (noiseLogParts δ.num.toNat δ.den n)

theorem noiseWeight_eq (δ : ℚ) (n : ℕ) :
    noiseWeight δ n = ⌈(4 * (4 * n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ noiseLog δ n⌉₊ := by
  rw [noiseWeight, scaleDyadic_eq]
  simp only [noiseLog, Nat.cast_mul, Nat.cast_ofNat]

theorem unary_noiseWeight (δ : ℚ) :
    ComputableInPolyTime (noiseWeight δ) encUnary encUnary := by
  have hp := unary_noiseLogParts δ.num.toNat δ.den
  have hc := unary_mul' (const 4) (unary_add' (unary_mul' (const 4) id') (const 1))
  have hpow : ComputableInPolyTime (fun n => 2 ^ (noiseLogParts δ.num.toNat δ.den n).2)
      encUnary encUnary := by
    refine binary_to_unary_bounded (binary_two_pow.comp hp.snd')
      (unary_add' (unary_mul' (const 2) (unary_add' (unary_noiseNumerator δ.den) (const 1)))
        (unary_noiseDenominator δ.num.toNat)) fun n => ?_
    exact two_pow_logRatioParts_le _ _ _
      (show (2 : ℕ) ^ 1 ≤ 2 ^ δ.den from Nat.pow_le_pow_right (by decide) δ.pos)
      (by unfold noiseNumerator noiseBase; positivity)
      (by unfold noiseDenominator; positivity)
  exact hp.fst'.ite' (unary_ceil_div.comp (hc.prod hpow)) (unary_mul' hc hpow)

end LevelledHE.Lib.EfficiencyAlt

end
