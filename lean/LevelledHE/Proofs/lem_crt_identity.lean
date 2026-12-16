module

public import LevelledHE.Statements.lem_crt_identity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas

/-! Proof of the bounded CRT recombination identity. -/

@[expose] public section

namespace LevelledHE

theorem lem_crt_identity : Statements.lem_crt_identity := by
  intro S hS hprime X hX0 hXlt
  let Q : ℕ := ∏ P ∈ S, P
  let A (P : ℕ) := ((X : ZMod P) * ((Q / P : ℕ) : ZMod P)⁻¹).val
  let R : ℤ := ∑ P ∈ S, ((Q / P : ℕ) : ℤ) * (A P : ℤ)
  rw [← Nat.cast_prod] at hXlt
  change X < (Q : ℤ) at hXlt
  rw [← Nat.cast_prod]
  change ∃ k : ℤ, 0 ≤ k ∧ k < S.card ∧ R = X + k * (Q : ℤ)
  have hQ : 0 < (Q : ℤ) := hX0.trans_lt hXlt
  have hcofactor (P : ℕ) (hP : P ∈ S) : Q / P = ∏ P' ∈ S.erase P, P' := by
    have hmul : P * (∏ P' ∈ S.erase P, P') = Q := Finset.mul_prod_erase S id hP
    rw [← hmul, Nat.mul_div_cancel_left _ (hprime P hP).pos]
  have hresidue (P : ℕ) (hP : P ∈ S) : (R : ZMod P) = (X : ZMod P) := by
    have : Fact P.Prime := ⟨hprime P hP⟩
    have hcop : P.Coprime (Q / P) := by
      rw [hcofactor P hP]
      exact Nat.Coprime.prod_right fun P' hP' =>
        (Nat.coprime_primes (hprime P hP) (hprime P' (Finset.mem_of_mem_erase hP'))).mpr
          (Finset.ne_of_mem_erase hP').symm
    have hne : ((Q / P : ℕ) : ZMod P) ≠ 0 := fun h =>
      ((hprime P hP).dvd_iff_not_coprime.mp ((ZMod.natCast_eq_zero_iff _ _).mp h)) hcop
    simp only [R, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_eq_single_of_mem P hP]
    · have hA : (A P : ZMod P) = (X : ZMod P) * ((Q / P : ℕ) : ZMod P)⁻¹ :=
        ZMod.natCast_zmod_val _
      rw [hA, mul_left_comm, mul_inv_cancel₀ hne, mul_one]
    · intro P' hP' hne'
      have hdvd : P ∣ Q / P' := by
        rw [hcofactor P' hP']
        exact Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hne'.symm, hP⟩)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul]
  have hdiv : (Q : ℤ) ∣ R - X := by
    change ((∏ P ∈ S, P : ℕ) : ℤ) ∣ R - X
    rw [Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime (fun P hP P' hP' hne =>
      ((Nat.coprime_primes (hprime P hP) (hprime P' hP')).mpr hne).isCoprime) ?_
    exact fun P hP => (ZMod.intCast_eq_intCast_iff_dvd_sub X R P).mp (hresidue P hP).symm
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun P _ =>
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hRlt : R < (S.card : ℤ) * (Q : ℤ) := by
    calc
      R < ∑ _P ∈ S, (Q : ℤ) := Finset.sum_lt_sum_of_nonempty hS fun P hP => by
        have : NeZero P := ⟨(hprime P hP).ne_zero⟩
        have hA : A P < P := ZMod.val_lt _
        have hmul : Q / P * P = Q :=
          Nat.div_mul_cancel (Finset.dvd_prod_of_mem id hP)
        have hcofpos : 0 < Q / P := by
          apply Nat.pos_of_mul_pos_right (b := P)
          rw [hmul]
          exact_mod_cast hQ
        have hlt := Nat.mul_lt_mul_of_pos_left hA hcofpos
        rw [hmul] at hlt
        exact_mod_cast hlt
      _ = (S.card : ℤ) * (Q : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨k, hk⟩ := hdiv
  have heq : R = X + k * (Q : ℤ) := by
    rw [mul_comm] at hk
    omega
  refine ⟨k, ?_, ?_, heq⟩
  · by_contra! hk0
    have hle := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) hQ.le
    rw [neg_one_mul] at hle
    omega
  · exact lt_of_mul_lt_mul_right
      (show k * (Q : ℤ) < (S.card : ℤ) * (Q : ℤ) by omega) hQ.le

end LevelledHE

end
