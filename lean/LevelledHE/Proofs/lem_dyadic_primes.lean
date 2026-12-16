module

public import LevelledHE.Statements.lem_dyadic_primes
public import LevelledHE.Proofs.lem_primorial
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial

@[expose] public section

namespace LevelledHE

open Finset Nat

theorem lem_dyadic_primes : Statements.lem_dyadic_primes := by
  intro n hn
  let f := fun p : ℕ => p ^ (centralBinom n).factorization p
  let low := (range (2 * n / 3 + 1)).filter Nat.Prime
  let high := (Ioc n (2 * n)).filter Nat.Prime
  have hfactor : centralBinom n = (∏ p ∈ low, f p) * ∏ p ∈ high, f p := by
    rw [← prod_pow_factorization_centralBinom n, ← prod_union]
    · apply (prod_subset (fun p hp => ?_) (fun p hp hnot => ?_)).symm
      · rcases mem_union.mp hp with hp | hp
        · have hp' := mem_range.mp (mem_filter.mp hp).1
          exact mem_range.mpr (by omega)
        · have hp' := (mem_Ioc.mp (mem_filter.mp hp).1).2
          exact mem_range.mpr (by omega)
      · by_cases hprime : Nat.Prime p
        · have hp₀ : 2 * n / 3 < p := by
            by_contra! h
            exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩))
          have hp₁ : p ≤ n := by
            by_contra! h
            have hp' := mem_range.mp hp
            exact hnot (mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h, by omega⟩, hprime⟩))
          simp only [factorization_centralBinom_of_two_mul_self_lt_three_mul
            (show 2 < n by omega) hp₁ (show 2 * n < 3 * p by omega), pow_zero]
        · simp [factorization_eq_zero_of_not_prime _ hprime]
    · refine disjoint_left.mpr fun p hp hp' => ?_
      have hp₀ := mem_range.mp (mem_filter.mp hp).1
      have hp₁ := (mem_Ioc.mp (mem_filter.mp hp').1).1
      omega
  have hlow : (∏ p ∈ low, f p) ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [← prod_filter_mul_prod_filter_not low (· ≤ Nat.sqrt (2 * n))]
    apply Nat.mul_le_mul
    · calc
        (∏ p ∈ low.filter (· ≤ Nat.sqrt (2 * n)), f p)
            ≤ ∏ _ ∈ low.filter (· ≤ Nat.sqrt (2 * n)), 2 * n :=
          prod_le_prod fun _ _ => pow_factorization_choose_le (by omega)
        _ ≤ (2 * n) ^ Nat.sqrt (2 * n) := by
          rw [prod_const]
          apply Nat.pow_le_pow_right (by omega)
          have hcard : (Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
            rw [Nat.card_Icc, Nat.add_sub_cancel]
          refine (card_le_card (t := Icc 1 (Nat.sqrt (2 * n))) fun p hp =>
            mem_Icc.mpr ⟨?_, (mem_filter.mp hp).2⟩).trans_eq hcard
          exact (mem_filter.mp (mem_filter.mp hp).1).2.pos
    · calc
        (∏ p ∈ low.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)), f p)
            ≤ ∏ p ∈ low.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)), p := by
          refine prod_le_prod fun p hp => ?_
          obtain ⟨hpl, hps⟩ := mem_filter.mp hp
          exact (Nat.pow_le_pow_right (mem_filter.mp hpl).2.pos
            (factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hps)))).trans_eq (pow_one p)
        _ ≤ ∏ p ∈ low, p :=
          prod_le_prod_of_subset_of_one_le (filter_subset _ _) fun p hp _ =>
            (mem_filter.mp hp).2.pos
        _ ≤ 4 ^ (2 * n / 3) :=
          (lem_primorial _ (by omega)).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have hhigh : (∏ p ∈ high, f p) ≤ ∏ p ∈ high, p := by
    refine prod_le_prod fun p hp => ?_
    obtain ⟨hp, hprime⟩ := mem_filter.mp hp
    have hpn := (mem_Ioc.mp hp).1
    have hsq : 2 * n < p ^ 2 := by
      have h := Nat.mul_lt_mul_of_pos_left hpn (by omega : 0 < 2)
      have h' := Nat.mul_le_mul_right p (show 2 ≤ p by omega)
      rw [pow_two]
      exact h.trans_le h'
    exact (Nat.pow_le_pow_right hprime.pos (factorization_choose_le_one hsq)).trans_eq (pow_one p)
  have hupper := hfactor.le.trans (Nat.mul_le_mul hlow hhigh)
  have hlower : 4 ^ n ≤ 2 * n * centralBinom n := by
    rcases eq_or_lt_of_le hn with rfl | h
    · decide
    · exact (four_pow_lt_mul_centralBinom n (by omega)).le.trans
        (Nat.mul_le_mul_right _ (by omega))
  have hupper' : (centralBinom n : ℝ) ≤
      (2 * n : ℝ) ^ Real.sqrt (2 * n) * (4 : ℝ) ^ ((2 * n : ℝ) / 3) *
        ∏ p ∈ high, (p : ℝ) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hupper
    push_cast [Nat.cast_prod] at hcast
    refine hcast.trans ?_
    simp only [← Real.rpow_natCast]
    have hsqrt : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * n) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Real.nat_sqrt_le_real_sqrt (a := 2 * n))
    have hdiv : ((2 * n / 3 : ℕ) : ℝ) ≤ (2 * n : ℝ) / 3 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3))
    gcongr
    · have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · norm_num
  have hmul : (4 : ℝ) ^ (n : ℝ) ≤ (2 * n : ℝ) * (centralBinom n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hlower
  have hpos : (0 : ℝ) < 2 * n := by positivity
  have h4 : (4 : ℝ) ^ (n : ℝ) =
      (2 : ℝ) ^ ((2 * n : ℝ) / 3) * (4 : ℝ) ^ ((2 * n : ℝ) / 3) := by
    have htwo (a : ℝ) : (4 : ℝ) ^ a = (2 : ℝ) ^ (2 * a) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
      norm_num
    rw [htwo n, htwo ((2 * n : ℝ) / 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hcombined := hmul.trans (mul_le_mul_of_nonneg_left hupper' hpos.le)
  rw [h4] at hcombined
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hpos _)]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4)
    ((2 * n : ℝ) / 3))
  refine hcombined.trans_eq ?_
  rw [Real.rpow_add hpos, Real.rpow_one]
  change _ = ((∏ p ∈ high, (p : ℝ)) * _) * _
  ring

end LevelledHE

end
