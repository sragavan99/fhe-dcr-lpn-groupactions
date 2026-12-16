module

public import LevelledHE.Statements.lem_dyadic_primes
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace LevelledHE.Lib.Primes

open Finset Nat Real

/-- Powers of two at least four allow either convention for the dyadic interval. -/
theorem filter_prime_Ico_pow_eq_Ioc (e : ℕ) (he : 2 ≤ e) :
    (Ico (2 ^ e) (2 * 2 ^ e)).filter Nat.Prime =
      (Ioc (2 ^ e) (2 * 2 ^ e)).filter Nat.Prime := by
  have hlo : ¬(2 ^ e).Prime := Nat.Prime.not_prime_pow he
  have hhi : ¬(2 * 2 ^ e).Prime := by
    rw [mul_comm, ← Nat.pow_succ]
    exact Nat.Prime.not_prime_pow (by omega)
  ext p
  simp only [mem_filter, mem_Ico, mem_Ioc]
  constructor
  · rintro ⟨⟨hp₁, hp₂⟩, hp⟩
    exact ⟨⟨lt_of_le_of_ne hp₁ (fun h => hlo (h ▸ hp)), hp₂.le⟩, hp⟩
  · rintro ⟨⟨hp₁, hp₂⟩, hp⟩
    exact ⟨⟨hp₁.le, lt_of_le_of_ne hp₂ (fun h => hhi (h ▸ hp))⟩, hp⟩

private theorem logb_prod_primes_Ioc_ge (hdy : Statements.lem_dyadic_primes) {n : ℕ}
    (hn : 3 ≤ n) :
    (2 * n : ℝ) / 3 - (Real.sqrt (2 * n) + 1) * logb 2 (2 * n) ≤
      logb 2 (∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, (p : ℝ)) := by
  have hnR : (0 : ℝ) < 2 * n := by
    have hn' : 0 < n := by omega
    positivity
  have hpos : 0 < (2 : ℝ) ^ ((2 * n : ℝ) / 3) / (2 * n : ℝ) ^ (Real.sqrt (2 * n) + 1) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hnR _)
  have hprod : 0 < ∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (mem_filter.mp hp).2.pos
  have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos hprod).2 (hdy n hn)
  rw [Real.logb_div (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
      (Real.rpow_pos_of_pos hnR _).ne',
    Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos hnR] at h
  exact h

private theorem mul_le_two_rpow_half {t : ℕ} (ht : 64 ≤ t) :
    256 * (t : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) / 2) := by
  induction t, ht using Nat.le_induction with
  | base =>
    norm_num [show (64 : ℝ) / 2 = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  | succ t ht ih =>
    have hstep : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt' (by norm_num)).2 (by norm_num)
    have htR : (64 : ℝ) ≤ t := by exact_mod_cast ht
    rw [Nat.cast_succ, add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    calc
      256 * ((t : ℝ) + 1) ≤ (256 * t) * (4 / 3) := by linarith
      _ ≤ (2 : ℝ) ^ ((t : ℝ) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) := by gcongr

private theorem sq_two_rpow_half (t : ℕ) :
    ((2 : ℝ) ^ ((t : ℝ) / 2)) ^ (2 : ℕ) = (2 : ℝ) ^ t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have he : ((t : ℝ) / 2) * ((2 : ℕ) : ℝ) = (t : ℝ) := by norm_num
  rw [he, Real.rpow_natCast]

/-- The dyadic product estimate supplies the count for the Paillier prime interval. -/
theorem card_primes_Ico_pow_gt (hdy : Statements.lem_dyadic_primes) (t : ℕ) (ht : 64 ≤ t) :
    (2 ^ (t - 1) : ℝ) / (2 * t) <
      (((Ico (2 ^ (t - 1)) (2 ^ t)).filter Nat.Prime).card : ℝ) := by
  let n : ℕ := 2 ^ (t - 1)
  have hn : 3 ≤ n :=
    (by decide : 3 ≤ 2 ^ (2 : ℕ)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hn₂ : 2 * n = 2 ^ t := by
    have he : t - 1 + 1 = t := by omega
    rw [← he, pow_succ']
  have hn₂R : (2 * n : ℝ) = (2 : ℝ) ^ t := by exact_mod_cast hn₂
  have hS : (Ico n (2 ^ t)).filter Nat.Prime = (Ioc n (2 * n)).filter Nat.Prime := by
    rw [← hn₂]
    exact filter_prime_Ico_pow_eq_Ioc (t - 1) (by omega)
  rw [hS]
  let S := (Ioc n (2 * n)).filter Nat.Prime
  have hlogpow : logb 2 ((2 : ℝ) ^ t) = t := by simp [Real.logb_pow]
  have hlogprod : logb 2 (∏ p ∈ S, (p : ℝ)) ≤ (S.card : ℝ) * t := by
    rw [Real.logb_prod S (fun p => (p : ℝ))
      (fun p hp => by exact_mod_cast (mem_filter.mp hp).2.ne_zero)]
    calc
      (∑ p ∈ S, logb 2 (p : ℝ)) ≤ ∑ _ ∈ S, (t : ℝ) := by
        refine sum_le_sum (fun p hp => ?_)
        have hp' := mem_filter.mp hp
        rw [← hlogpow, ← hn₂R]
        apply (Real.logb_le_logb (by norm_num) (by exact_mod_cast hp'.2.pos)
          (by rw [hn₂R]; positivity)).2
        exact_mod_cast (mem_Ioc.mp hp'.1).2
      _ = (S.card : ℝ) * t := by simp
  have h := (logb_prod_primes_Ioc_ge hdy hn).trans hlogprod
  rw [hn₂R, hlogpow, ← sq_two_rpow_half t, Real.sqrt_sq (by positivity)] at h
  let a : ℝ := (2 : ℝ) ^ ((t : ℝ) / 2)
  have ha : 256 * (t : ℝ) ≤ a := mul_le_two_rpow_half ht
  have htR : (64 : ℝ) ≤ t := by exact_mod_cast ht
  have hsmall : (a + 1) * t < a ^ 2 / 12 := by
    have hta : 24 * (t : ℝ) ≤ a := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hta) (show 0 ≤ a by linarith),
      mul_pos (show 0 < a - 1 by linarith) (show 0 < (t : ℝ) by linarith)]
  have hbound : (a ^ 2) / 4 < (S.card : ℝ) * t := by
    change a ^ 2 / 3 - (a + 1) * t ≤ (S.card : ℝ) * t at h
    linarith
  apply (div_lt_iff₀ (show 0 < (2 * t : ℝ) by linarith)).2
  have hnR : (2 : ℝ) ^ (t - 1 : ℕ) = a ^ 2 / 2 := by
    have hcast : (2 : ℝ) ^ (t - 1 : ℕ) = (n : ℝ) := by
      simp only [n, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast, show a ^ 2 = (2 : ℝ) ^ t from sq_two_rpow_half t, ← hn₂R]
    ring
  rw [hnR]
  calc
    a ^ 2 / 2 < 2 * ((S.card : ℝ) * t) := by linarith
    _ = (S.card : ℝ) * (2 * t) := by ring

/-- The same dyadic estimate gives a product above the CRT search threshold. -/
theorem crt_primes_prod_gt (hdy : Statements.lem_dyadic_primes) {t e : ℕ} (ht : 64 ≤ t)
    (hylo : 4096 * t ^ 2 ≤ 2 ^ e) (hyhi : 2 ^ e < 8192 * t ^ 2) :
    2 ^ (16 * t ^ 2) < ∏ p ∈ (Ico (2 ^ e) (2 * 2 ^ e)).filter Nat.Prime, p := by
  let y : ℕ := 2 ^ e
  have ht₁ : 1 ≤ t := by omega
  have ht₂ : 1 ≤ t ^ 2 := Nat.pow_pos (by omega)
  have hy : 4096 ≤ y := (Nat.le_mul_of_pos_right _ (by omega)).trans hylo
  have he : 2 ≤ e := by
    by_contra! h
    have hh : y ≤ 2 ^ (1 : ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [filter_prime_Ico_pow_eq_Ioc e he]
  let S := (Ioc y (2 * y)).filter Nat.Prime
  have htR : (64 : ℝ) ≤ t := by exact_mod_cast ht
  have hyloR : 4096 * (t : ℝ) ^ 2 ≤ y := by exact_mod_cast hylo
  have hyhiR : (y : ℝ) < 8192 * (t : ℝ) ^ 2 := by exact_mod_cast hyhi
  have h₂y : (0 : ℝ) < 2 * y := by
    have hy' : 0 < y := by omega
    positivity
  have hsq : Real.sqrt (2 * y) < 128 * (t : ℝ) :=
    (Real.sqrt_lt' (by linarith)).2 (by linarith)
  have hpow : 16384 * (t : ℝ) ^ 2 ≤ (2 : ℝ) ^ t := by
    have ha := mul_le_two_rpow_half ht
    rw [← sq_two_rpow_half t]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ (t : ℝ) by linarith)]
  have hlog : logb 2 (2 * y) ≤ t := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) h₂y, Real.rpow_natCast]
    exact (show (2 * y : ℝ) ≤ 16384 * (t : ℝ) ^ 2 by linarith).trans hpow
  have hsmall : (Real.sqrt (2 * y) + 1) * logb 2 (2 * y) ≤ 129 * (t : ℝ) ^ 2 := by
    calc
      (Real.sqrt (2 * y) + 1) * logb 2 (2 * y) ≤ (129 * (t : ℝ)) * t :=
        mul_le_mul (by linarith) hlog (by
          apply Real.logb_nonneg (by norm_num)
          have : (4096 : ℝ) ≤ y := by exact_mod_cast hy
          linarith) (by positivity)
      _ = 129 * (t : ℝ) ^ 2 := by ring
  have hlogprod := logb_prod_primes_Ioc_ge hdy (show 3 ≤ y by omega)
  have h : (16 * t ^ 2 : ℝ) < logb 2 (∏ p ∈ S, (p : ℝ)) := by
    change (2 * y : ℝ) / 3 - (Real.sqrt (2 * y) + 1) * logb 2 (2 * y) ≤
      logb 2 (∏ p ∈ S, (p : ℝ)) at hlogprod
    nlinarith [sq_nonneg (t : ℝ)]
  have hprod : 0 < ∏ p ∈ S, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (mem_filter.mp hp).2.pos
  have hp := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hprod).1 h
  rw [← Nat.cast_prod] at hp
  have hp' : (2 : ℝ) ^ (16 * t ^ 2 : ℕ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
    simpa only [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hp
  exact_mod_cast hp'

private theorem sqrt_mul_logb_lt {z : ℝ} (hz : 1472 ≤ z) :
    (Real.sqrt z + 1) * logb 2 z < 29 / 96 * z := by
  have hs : (38 : ℝ) ≤ Real.sqrt z :=
    (Real.le_sqrt' (by norm_num)).2 (by linarith)
  have hs₀ : (38 : ℝ) ≤ Real.sqrt 1472 :=
    (Real.le_sqrt' (by norm_num)).2 (by norm_num)
  have hlog₀ : logb 2 1472 ≤ 11 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num),
      show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hexp : Real.exp 2 ≤ 1472 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_nonneg (Real.exp_pos 1).le (sub_nonneg.mpr Real.exp_one_lt_three.le)]
  have hratio := Real.log_div_sqrt_antitoneOn
    (show (1472 : ℝ) ∈ Set.Ici (Real.exp 2) from hexp)
    (show z ∈ Set.Ici (Real.exp 2) from hexp.trans hz) hz
  have hratio' : logb 2 z / Real.sqrt z ≤ logb 2 1472 / Real.sqrt 1472 := by
    simpa only [Real.logb, div_right_comm _ (Real.log 2) (_ : ℝ)] using
      div_le_div_of_nonneg_right hratio (Real.log_pos (by norm_num)).le
  have hratio'' : logb 2 z ≤ (11 / 38 : ℝ) * Real.sqrt z := by
    apply (div_le_iff₀ (show 0 < Real.sqrt z by linarith)).1
    refine hratio'.trans (div_le_div_of_nonneg_right hlog₀ (by positivity) |>.trans ?_)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs₀
  have hsSq : Real.sqrt z ^ 2 = z := Real.sq_sqrt (by linarith)
  calc
    (Real.sqrt z + 1) * logb 2 z ≤ (39 / 38 * Real.sqrt z) * (11 / 38 * Real.sqrt z) :=
      mul_le_mul (by linarith) hratio'' (Real.logb_nonneg (by norm_num) (by linarith))
        (by positivity)
    _ = (39 * 11 / 38 ^ 2) * Real.sqrt z ^ 2 := by ring
    _ = (39 * 11 / 38 ^ 2) * z := by rw [hsSq]
    _ < 29 / 96 * z := by nlinarith

/-- The interval for the small-prime search has product above the threshold and an upper
endpoint below thirty-three times the binary logarithm of the threshold. -/
theorem small_primes_prod_gt (hdy : Statements.lem_dyadic_primes) {T : ℕ}
    (hT : 46 < logb 2 T) :
    let n := ⌈16 * logb 2 T⌉₊
    3 ≤ n ∧ (2 * n : ℝ) < 33 * logb 2 T ∧
      T < ∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, p := by
  let L := logb 2 (T : ℝ)
  let n := ⌈16 * L⌉₊
  have hceil : 16 * L ≤ (n : ℝ) := Nat.le_ceil _
  have hceil' : (n : ℝ) < 16 * L + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ 16 * L)
  have hn : 3 ≤ n := by
    have h : (3 : ℝ) ≤ n := by linarith
    exact_mod_cast h
  have hz : (1472 : ℝ) ≤ 2 * n := by linarith
  refine ⟨hn, by linarith, ?_⟩
  let S := (Ioc n (2 * n)).filter Nat.Prime
  have hlogprod := logb_prod_primes_Ioc_ge hdy hn
  have hsmall := sqrt_mul_logb_lt hz
  have hlog : L < logb 2 (∏ p ∈ S, (p : ℝ)) := by linarith
  have hTpos : (0 : ℝ) < T := by
    by_contra! h
    have hzero : (T : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hzero, Real.logb_zero] at hT
    norm_num at hT
  have hProdPos : 0 < ∏ p ∈ S, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (mem_filter.mp hp).2.pos
  have hp := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hTpos hProdPos).1 hlog
  rw [← Nat.cast_prod] at hp
  exact_mod_cast hp

end LevelledHE.Lib.Primes

end
