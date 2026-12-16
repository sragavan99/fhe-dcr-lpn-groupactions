module

public import LevelledHE.Defs.AppCircuit
import LevelledHE.Sanity.Paillier
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Arithmetic of the decoder

The selected product fits in the product word. The weighted sum fits in the
reduction word, preserves the residue modulo the square of the modulus, and
can be tested using translated copies of one interval.
-/

@[expose] public section

namespace LevelledHE.Lib.Decoder

/-- The width of the weighted sum. -/
def reductionWidth (t : ℕ) : ℕ := 4 * t + Nat.clog 2 (paramΛ t)

/-- The residue used to weight the bit in position `i`. -/
def residueWeight (N i : ℕ) : ℕ := 2 ^ i % (N ^ 2)

/-- The weighted sum in the reduction stage. -/
def reductionValue (t N X : ℕ) : ℕ :=
  ∑ i : Fin (paramΛ t), if X.testBit i then residueWeight N i else 0

/-- The lower endpoint of the acceptance interval for quotient `z`. -/
def intervalLower (N z : ℕ) : ℕ := z * N ^ 2 + (1 + N * ((N + 3) / 4))

/-- One past the upper endpoint of the acceptance interval for quotient `z`. -/
def intervalUpper (N z : ℕ) : ℕ := z * N ^ 2 + (2 + N * (3 * N / 4))

theorem modulus_ge_two {t N : ℕ} (hN : IsModulus t N) : 2 ≤ N := by
  obtain ⟨p, q, hp, hq, _, _, _, _, _, rfl⟩ := hN
  exact hp.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos)

theorem modulus_sq_lt_two_pow {t N : ℕ} (ht : 1 ≤ t) (hN : IsModulus t N) :
    N ^ 2 < 2 ^ (4 * t) := by
  have h := (Sanity.Paillier.nstar_le_of_isModulus ht hN).2
  rw [show 4 * t = 2 * t * 2 by omega, pow_mul]
  exact Nat.pow_lt_pow_left h (by decide)

theorem selected_factor_lt {t N : ℕ} {c : List ℕ} (ht : 1 ≤ t) (hN : IsModulus t N)
    (hc : IsDecList t N c) (x : Fin (4 * t) → Bool) (i : Fin (4 * t)) :
    c.getD i 0 ^ (x i).toNat < 2 ^ (4 * t) := by
  cases hx : x i
  · simp only [Bool.toNat_false, pow_zero]
    exact Nat.one_lt_two_pow (by omega)
  · simp only [Bool.toNat_true, pow_one]
    have hi : (i : ℕ) < c.length := hc.1.symm ▸ i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact (hc.2 _ (List.getElem_mem _)).trans (modulus_sq_lt_two_pow ht hN)

theorem selectedProduct_lt {t N : ℕ} {c : List ℕ} (ht : 1 ≤ t) (hN : IsModulus t N)
    (hc : IsDecList t N c) (x : Fin (4 * t) → Bool) :
    selectedProduct t c x < 2 ^ (paramΛ t) := by
  unfold selectedProduct
  calc
    (∏ i : Fin (4 * t), c.getD i 0 ^ (x i).toNat) ≤ (2 ^ (4 * t)) ^ (4 * t) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_pow_card Finset.univ
          (fun i : Fin (4 * t) => c.getD i 0 ^ (x i).toNat) (2 ^ (4 * t))
          (fun i _ => (selected_factor_lt ht hN hc x i).le)
    _ = 2 ^ (16 * t ^ 2) := by rw [← pow_mul]; congr 1; ring
    _ < 2 ^ paramΛ t := Nat.pow_lt_pow_right (by decide) (by simp [paramΛ])

theorem reduction_capacity {t N : ℕ} (ht : 1 ≤ t) (hN : IsModulus t N) :
    paramΛ t * (N ^ 2) ≤ 2 ^ (reductionWidth t) := by
  rw [reductionWidth, pow_add, Nat.mul_comm]
  exact Nat.mul_le_mul (modulus_sq_lt_two_pow ht hN).le (Nat.le_pow_clog (by decide) _)

private theorem reductionValue_lt_capacity (t : ℕ) {N : ℕ} (hN : 0 < N) (X : ℕ) :
    reductionValue t N X < paramΛ t * N ^ 2 := by
  have hpow : 0 < N ^ 2 := Nat.pow_pos hN
  calc
    reductionValue t N X ≤ ∑ _i : Fin (paramΛ t), (N ^ 2 - 1) := by
      apply Finset.sum_le_sum
      intro i _
      unfold residueWeight
      split_ifs
      · exact Nat.le_sub_one_of_lt (Nat.mod_lt _ hpow)
      · exact Nat.zero_le _
    _ = paramΛ t * (N ^ 2 - 1) := by simp
    _ < paramΛ t * N ^ 2 :=
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hpow (by decide)) (by simp [paramΛ])

theorem reductionValue_lt {t N : ℕ} (ht : 1 ≤ t) (hN : IsModulus t N) (X : ℕ) :
    reductionValue t N X < 2 ^ (reductionWidth t) :=
  (reductionValue_lt_capacity t (by have := modulus_ge_two hN; omega) X).trans_le
    (reduction_capacity ht hN)

private theorem sum_bit_weights (u X : ℕ) (hX : X < 2 ^ u) :
    (∑ i : Fin u, if X.testBit i then 2 ^ (i : ℕ) else 0) = X := by
  induction u generalizing X with
  | zero => simp at hX; simp [hX]
  | succ u ih =>
    rw [Fin.sum_univ_succ]
    rw [pow_succ'] at hX
    have hquot : X / 2 < 2 ^ u := by omega
    have hstep (i : Fin u) :
        (if X.testBit i.succ then 2 ^ (i.succ : ℕ) else 0) =
          2 * (if (X / 2).testBit i then 2 ^ (i : ℕ) else 0) := by
      simp only [Fin.val_succ, pow_succ', Nat.testBit_div_two]
      split_ifs <;> simp
    simp only [hstep, ← Finset.mul_sum, ih _ hquot, Fin.val_zero, pow_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one X with h | h
    · simp [h]; omega
    · simp [h]; omega

theorem reductionValue_mod_eq (t N X : ℕ) (hX : X < 2 ^ (paramΛ t)) :
    reductionValue t N X % (N ^ 2) = X % (N ^ 2) := by
  have h : reductionValue t N X ≡
      (∑ i : Fin (paramΛ t), if X.testBit i then 2 ^ (i : ℕ) else 0) [MOD N ^ 2] := by
    apply Nat.ModEq.sum
    intro i _
    by_cases hi : X.testBit i <;> simp [hi, Nat.ModEq, residueWeight]
  rw [sum_bit_weights _ _ hX] at h
  exact h

private theorem upper_offset_le_sq {N : ℕ} (hN : 2 ≤ N) :
    2 + N * (3 * N / 4) ≤ N ^ 2 := by
  have h : 3 * N / 4 + 1 ≤ N := by omega
  calc
    2 + N * (3 * N / 4) ≤ N * (3 * N / 4 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ h

private theorem lower_le_upper (N z : ℕ) (hN : 2 ≤ N) :
    intervalLower N z ≤ intervalUpper N z := by
  have h : (N + 3) / 4 ≤ 3 * N / 4 := by omega
  have hm := Nat.mul_le_mul_left N h
  unfold intervalLower intervalUpper
  omega

theorem intervals_in_range {t N : ℕ} (ht : 1 ≤ t) (hN : IsModulus t N) (z : Fin (paramΛ t)) :
    1 ≤ intervalLower N z ∧ intervalLower N z ≤ 2 ^ (reductionWidth t) ∧
      1 ≤ intervalUpper N z ∧ intervalUpper N z ≤ 2 ^ (reductionWidth t) := by
  have kup : intervalUpper N z ≤ (z + 1) * N ^ 2 := by
    rw [intervalUpper, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (upper_offset_le_sq (modulus_ge_two hN)) _
  have h := (kup.trans (Nat.mul_le_mul_right _ z.isLt)).trans (reduction_capacity ht hN)
  exact ⟨by unfold intervalLower; omega, (lower_le_upper _ _ (modulus_ge_two hN)).trans h,
    by unfold intervalUpper; omega, h⟩

theorem exists_interval_iff {t N R : ℕ} (hN : 2 ≤ N) (hR : R < paramΛ t * N ^ 2) :
    (∃ z : Fin (paramΛ t), intervalLower N z ≤ R ∧ R < intervalUpper N z) ↔
      1 + N * ((N + 3) / 4) ≤ R % N ^ 2 ∧ R % N ^ 2 ≤ 1 + N * (3 * N / 4) := by
  have hq : 0 < N ^ 2 := Nat.pow_pos (by omega)
  have hdecomp := Nat.mod_add_div R (N ^ 2)
  constructor
  · rintro ⟨z, hlo, hhi⟩
    unfold intervalLower at hlo
    unfold intervalUpper at hhi
    have hlow : z * N ^ 2 ≤ R := by omega
    have hupp : R < (z + 1) * N ^ 2 := by
      rw [Nat.add_mul, Nat.one_mul]
      exact hhi.trans_le (Nat.add_le_add_left (upper_offset_le_sq hN) _)
    have hdiv : R / N ^ 2 = z := Nat.div_eq_of_lt_le hlow hupp
    rw [hdiv, Nat.mul_comm (N ^ 2)] at hdecomp
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨R / N ^ 2, (Nat.div_lt_iff_lt_mul hq).2 hR⟩, ?_, ?_⟩
    all_goals
      simp only [intervalLower, intervalUpper]
      rw [Nat.mul_comm (N ^ 2)] at hdecomp
      omega

/-- The disjunction of the interval tests computes the frozen decoder predicate. -/
theorem decoder_interval_eq {t N : ℕ} {c : List ℕ} (ht : 1 ≤ t) (hN : IsModulus t N)
    (hc : IsDecList t N c) (x : Fin (4 * t) → Bool) :
    let R := reductionValue t N (selectedProduct t c x)
    decide (∃ z : Fin (paramΛ t), intervalLower N z ≤ R ∧ R < intervalUpper N z) =
      dec t N c x := by
  dsimp only
  unfold dec
  have hN' : 0 < N := by have := modulus_ge_two hN; omega
  rw [decide_eq_decide]
  rw [exists_interval_iff (modulus_ge_two hN) (reductionValue_lt_capacity _ hN' _),
    reductionValue_mod_eq _ _ _ (selectedProduct_lt ht hN hc x)]

end LevelledHE.Lib.Decoder

end
