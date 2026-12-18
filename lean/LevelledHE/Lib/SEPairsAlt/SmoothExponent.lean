module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

namespace LevelledHE.Lib.SEPairsAlt

/-- A single exponent divisible by the odd parts of every smooth predecessor smaller than
`2^t`. Using a factorial in place of an lcm keeps the same polynomial bit bound. -/
def smoothOddExponent (B t : ℕ) : ℕ := ordCompl[2] (B.factorial ^ t)

theorem dvd_smoothExponent {B n t : ℕ} (hn : 0 < n) (hnt : n < 2 ^ t)
    (hs : ∀ r, r.Prime → r ∣ n → r ≤ B) : n ∣ B.factorial ^ t := by
  apply (Nat.factorization_le_iff_dvd hn.ne' (pow_ne_zero _ (Nat.factorial_ne_zero B))).mp
  intro r
  by_cases hr : n.factorization r = 0
  · simp [hr]
  · have hrp : r.Prime := by
      by_contra np
      exact hr (Nat.factorization_eq_zero_of_not_prime n np)
    have hrd := Nat.dvd_of_factorization_pos hr
    have hrB := hs r hrp hrd
    have hrBd := Nat.dvd_factorial hrp.pos hrB
    have hrn : r ^ n.factorization r ∣ n :=
      (hrp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
    have hpow : 2 ^ n.factorization r < 2 ^ t :=
      (Nat.pow_le_pow_left hrp.two_le _).trans_lt ((Nat.le_of_dvd hn hrn).trans_lt hnt)
    have hlt : n.factorization r < t := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
    exact (hrp.pow_dvd_iff_le_factorization (pow_ne_zero _ (Nat.factorial_ne_zero B))).mp
      ((Nat.pow_dvd_pow _ hlt.le).trans (pow_dvd_pow_of_dvd hrBd _))

theorem ordCompl_dvd_smoothOddExponent {B n t : ℕ} (hn : 0 < n) (hnt : n < 2 ^ t)
    (hs : ∀ r, r.Prime → r ∣ n → r ≤ B) : ordCompl[2] n ∣ smoothOddExponent B t :=
  Nat.ordCompl_dvd_ordCompl_of_dvd (dvd_smoothExponent hn hnt hs) 2

theorem smoothOddExponent_pos (B t : ℕ) : 0 < smoothOddExponent B t :=
  Nat.ordCompl_pos _ (pow_ne_zero _ (Nat.factorial_ne_zero B))

theorem smoothOddExponent_odd (B t : ℕ) : Odd (smoothOddExponent B t) :=
  Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp
    (Nat.not_dvd_ordCompl Nat.prime_two (pow_ne_zero _ (Nat.factorial_ne_zero B))))

/-- An explicit polynomial bit bound for the advice exponent. -/
theorem smoothOddExponent_lt_pow (B t : ℕ) :
    smoothOddExponent B t < 2 ^ (t * B * (B + 1) + 1) := by
  have hpow : B ≤ 2 ^ (B + 1) := (Nat.lt_two_pow_self (n := B)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  calc
    _ ≤ B.factorial ^ t := Nat.div_le_self _ _
    _ ≤ (B ^ B) ^ t := Nat.pow_le_pow_left B.factorial_le_pow _
    _ ≤ ((2 ^ (B + 1)) ^ B) ^ t := Nat.pow_le_pow_left (Nat.pow_le_pow_left hpow _) _
    _ = 2 ^ (t * B * (B + 1)) := by rw [← pow_mul, ← pow_mul]; congr 1; ac_rfl
    _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end LevelledHE.Lib.SEPairsAlt

end
