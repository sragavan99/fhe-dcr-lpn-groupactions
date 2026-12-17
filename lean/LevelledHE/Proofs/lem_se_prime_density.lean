module

public import LevelledHE.Statements.lem_se_prime_density
public import LevelledHE.Proofs.lem_dyadic_primes
public import LevelledHE.Lib.Primes.Estimates

@[expose] public section

namespace LevelledHE

open Finset Real

/-- The dyadic error bound follows the induction in
`LevelledHE.Lib.Primes.card_primes_Ico_pow_gt`, with constants suited to length 17. -/
private theorem se_dyadic_error (t : ℕ) (ht : 17 ≤ t) :
    (Real.sqrt ((2 : ℝ) ^ t) + 1) * t < (2 : ℝ) ^ t / 12 := by
  have hsquare (s : ℕ) : ((2 : ℝ) ^ ((s : ℝ) / 2)) ^ (2 : ℕ) = (2 : ℝ) ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((s : ℝ) / 2) * ((2 : ℕ) : ℝ) = s by norm_num, Real.rpow_natCast]
  have hlarge : 20 * (t : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) / 2) := by
    induction t, ht using Nat.le_induction with
    | base =>
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (((17 : ℕ) : ℝ) / 2)),
          hsquare]
        exact (Real.le_sqrt' (by norm_num)).2 (by norm_num)
    | succ s hs ih =>
        have hstep : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact (Real.le_sqrt' (by norm_num)).2 (by norm_num)
        have hsR : (17 : ℝ) ≤ s := by exact_mod_cast hs
        rw [Nat.cast_succ, add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        calc
          20 * ((s : ℝ) + 1) ≤ (20 * s) * (4 / 3) := by linarith
          _ ≤ (2 : ℝ) ^ ((s : ℝ) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) := by gcongr
  rw [← hsquare t, Real.sqrt_sq (by positivity)]
  set a := (2 : ℝ) ^ ((t : ℝ) / 2)
  change 20 * (t : ℝ) ≤ a at hlarge
  have htR : (17 : ℝ) ≤ t := by exact_mod_cast ht
  nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (show 0 ≤ a by linarith),
    mul_pos (show 0 < (t : ℝ) by linarith) (show 0 < a - 2 by linarith)]

theorem lem_se_prime_density : Statements.lem_se_prime_density := by
  rintro b ⟨k, rfl⟩ hb
  have hk : 16 ≤ k := by
    by_contra! h
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) h)) hb
  let b : ℕ := 2 ^ k
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hpow : (2 * b : ℝ) = (2 : ℝ) ^ (k + 1 : ℕ) := by
    rw [pow_succ']
    simp only [b, Nat.cast_pow, Nat.cast_ofNat]
  let primes := (Ico b (2 * b)).filter Nat.Prime
  change (b : ℝ) / (2 * Real.logb 2 (2 * (b : ℝ))) < (primes.card : ℝ) ∧
    2 ^ (b / 2) < ∏ p ∈ primes, p
  have hprimes : (Ioc b (2 * b)).filter Nat.Prime = primes :=
    (Lib.Primes.filter_prime_Ico_pow_eq_Ioc k (by omega)).symm
  have hlogpow : logb 2 (2 * b) = (k + 1 : ℕ) := by rw [hpow]; simp [Real.logb_pow]
  have hlogpowpos : 0 < logb 2 (2 * b) := by rw [hlogpow]; positivity
  have hb3 : 3 ≤ b := (by decide : 3 ≤ 2 ^ 16).trans hb
  have hdy := lem_dyadic_primes b hb3
  rw [hprimes] at hdy
  have hpos : 0 < ∏ p ∈ primes, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (mem_filter.mp hp).2.pos
  have hbase : (0 : ℝ) < 2 * b := by positivity
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity) hpos).2 hdy
  rw [Real.logb_div (by positivity : (2 : ℝ) ^ ((2 * b : ℝ) / 3) ≠ 0)
    (Real.rpow_pos_of_pos hbase _).ne',
    Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos hbase] at hlog
  have herr := se_dyadic_error (k + 1) (by omega)
  rw [← hpow, ← hlogpow] at herr
  have hprodlog : (b : ℝ) / 2 < logb 2 (∏ p ∈ primes, (p : ℝ)) := by linarith
  have hupper : logb 2 (∏ p ∈ primes, (p : ℝ)) ≤ (primes.card : ℝ) * logb 2 (2 * b) := by
    rw [Real.logb_prod primes (fun p => (p : ℝ))
      (fun p hp => by exact_mod_cast (mem_filter.mp hp).2.ne_zero)]
    calc
      (∑ p ∈ primes, logb 2 (p : ℝ)) ≤ ∑ _ ∈ primes, logb 2 (2 * b) := by
        refine sum_le_sum (fun p hp => ?_)
        have hp' := mem_filter.mp hp
        exact (Real.logb_le_logb (by norm_num) (by exact_mod_cast hp'.2.pos) hbase).2
          (by exact_mod_cast (mem_Ico.mp hp'.1).2.le)
      _ = (primes.card : ℝ) * logb 2 (2 * b) := by simp
  constructor
  · apply (div_lt_iff₀ (by positivity : 0 < 2 * logb 2 (2 * (b : ℝ)))).2
    nlinarith [hprodlog.trans_le hupper]
  · have hp := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hpos).1 hprodlog
    have hl : ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) / 2 := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := b) (n := 2))
    rw [← Nat.cast_prod] at hp
    exact_mod_cast (show (2 : ℝ) ^ (b / 2 : ℕ) < ((∏ p ∈ primes, p : ℕ) : ℝ) from by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hl).trans_lt hp)

end LevelledHE

end
