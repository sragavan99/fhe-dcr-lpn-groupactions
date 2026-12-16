module

public import LevelledHE.Defs.Transition
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace LevelledHE.Lib.Costs

open MvPolynomial

/-- Sum of the absolute values of the coefficients. This controls both each individual coefficient
and the evaluation at every Boolean point. -/
def coeffMass {σ : Type*} (p : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ p.support, (p.coeff m).natAbs

variable {σ : Type*} {p q : MvPolynomial σ ℤ}

@[simp] theorem coeffMass_zero : coeffMass (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coeffMass]

@[simp] theorem coeffMass_monomial (m : σ →₀ ℕ) (a : ℤ) :
    coeffMass (monomial m a) = a.natAbs := by
  change (monomial m a).coeff.sum (fun _ c => Int.natAbs c) = a.natAbs
  exact sum_monomial_eq (by simp)

@[simp] theorem coeffMass_C (a : ℤ) : coeffMass (C a : MvPolynomial σ ℤ) = a.natAbs :=
  coeffMass_monomial 0 a

@[simp] theorem coeffMass_one : coeffMass (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← map_one C, coeffMass_C]
  rfl

@[simp] theorem coeffMass_X (i : σ) : coeffMass (X i : MvPolynomial σ ℤ) = 1 := by
  exact coeffMass_monomial (Finsupp.single i 1) 1

theorem natAbs_coeff_le_coeffMass (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ coeffMass p := by
  classical
  by_cases h : m ∈ p.support
  · exact Finset.single_le_sum (f := fun s => (p.coeff s).natAbs) (fun _ _ => Nat.zero_le _) h
  · rw [notMem_support_iff.mp h, Int.natAbs_zero]
    exact Nat.zero_le _

private theorem coeffMass_eq_sum_of_support_subset [DecidableEq σ]
    {s : Finset (σ →₀ ℕ)} (h : p.support ⊆ s) :
    coeffMass p = ∑ m ∈ s, (p.coeff m).natAbs := by
  apply Finset.sum_subset h
  intro i _ hi
  simp [notMem_support_iff.mp hi]

theorem coeffMass_add_le (p q : MvPolynomial σ ℤ) :
    coeffMass (p + q) ≤ coeffMass p + coeffMass q := by
  classical
  let s := p.support ∪ q.support
  rw [coeffMass_eq_sum_of_support_subset (s := s) support_add,
    coeffMass_eq_sum_of_support_subset (s := s) Finset.subset_union_left,
    coeffMass_eq_sum_of_support_subset (s := s) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    exact Int.natAbs_add_le (p.coeff m) (q.coeff m)

@[simp] theorem coeffMass_neg (p : MvPolynomial σ ℤ) : coeffMass (-p) = coeffMass p := by
  simp [coeffMass]

theorem coeffMass_sub_le (p q : MvPolynomial σ ℤ) :
    coeffMass (p - q) ≤ coeffMass p + coeffMass q := by
  simpa only [← sub_eq_add_neg, coeffMass_neg] using coeffMass_add_le p (-q)

theorem coeffMass_sum_le {α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    coeffMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeffMass_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeffMass_mul_le (p q : MvPolynomial σ ℤ) :
    coeffMass (p * q) ≤ coeffMass p * coeffMass q := by
  classical
  rw [MvPolynomial.mul_def]
  change coeffMass (∑ m ∈ p.support, ∑ n ∈ q.support,
    monomial (m + n) (p.coeff m * q.coeff n)) ≤ _
  apply (coeffMass_sum_le _ _).trans
  calc
    _ ≤ ∑ m ∈ p.support, ∑ n ∈ q.support,
        coeffMass (monomial (m + n) (p.coeff m * q.coeff n)) :=
      Finset.sum_le_sum fun _ _ => coeffMass_sum_le _ _
    _ = _ := by
      simp only [coeffMass_monomial, Int.natAbs_mul]
      unfold coeffMass
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

theorem coeffMass_prod_le {α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    coeffMass (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeffMass_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem natAbs_boolEval_le_coeffMass (z : σ → Bool) (p : MvPolynomial σ ℤ) :
    (boolEval z p).natAbs ≤ coeffMass p := by
  conv_lhs => rw [p.as_sum]
  simp only [boolEval, map_sum, eval_monomial]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [Int.natAbs_mul]
  refine (Nat.mul_le_mul_left _ ?_).trans_eq (Nat.mul_one _)
  unfold Finsupp.prod
  rw [Int.natAbs_prod]
  exact Finset.prod_le_one fun i hi => by
    cases h : z i <;> simp [h, Finsupp.mem_support_iff.mp hi]

theorem natAbs_mobiusCoeff_le {F : (σ → Bool) → ℤ} [DecidableEq σ]
    (I : Finset σ) {B : ℕ} (h : ∀ J ⊆ I, (F (indicatorPoint J)).natAbs ≤ B) :
    (mobiusCoeff F I).natAbs ≤ 2 ^ I.card * B := by
  unfold mobiusCoeff
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _J ∈ I.powerset, B := by
      apply Finset.sum_le_sum
      intro J hJ
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
        using h J (Finset.mem_powerset.mp hJ)
    _ = _ := by simp [Finset.card_powerset]

/-- The Möbius expansion uses at most one sign-weighted contribution for each subset of each
coefficient index. Using the whole indicator set gives a convenient uniform coefficient sum. -/
theorem coeffMass_multilinearOf_le [Fintype σ] [DecidableEq σ] {F : (σ → Bool) → ℤ}
    {B : ℕ} (h : ∀ z, (F z).natAbs ≤ B) :
    coeffMass (multilinearOf F) ≤ 2 ^ (2 * Fintype.card σ) * B := by
  unfold multilinearOf
  refine (coeffMass_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _I : Finset σ, 2 ^ Fintype.card σ * B := by
      apply Finset.sum_le_sum
      intro I _
      have hprod : coeffMass (monomialOf I : MvPolynomial σ ℤ) ≤ 1 := by
        simpa only [monomialOf, coeffMass_X, Finset.prod_const_one] using
          coeffMass_prod_le I (fun x => (X x : MvPolynomial σ ℤ))
      refine (coeffMass_mul_le _ _).trans ?_
      rw [coeffMass_C]
      have hmob := natAbs_mobiusCoeff_le I (fun J _ => h (indicatorPoint J))
      simpa only [Nat.mul_one] using Nat.mul_le_mul
        (hmob.trans (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide)
          (Finset.card_le_univ I)))) hprod
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_id]
      rw [← Nat.mul_assoc, ← pow_add, two_mul]

private theorem natAbs_choose_le (z : ℤ) (i : ℕ) :
    (Ring.choose z i).natAbs ≤ 2 ^ (z.natAbs + i) := by
  cases i with
  | zero => simp only [Ring.choose_zero_right, Int.natAbs_one, Nat.add_zero]; exact Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  | succ i =>
    cases z with
    | ofNat n =>
      rw [show (Int.ofNat n : ℤ) = (n : ℤ) by rfl, Ring.choose_natCast, Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow n (i + 1)).trans (Nat.pow_le_pow_right (by decide) (by omega))
    | negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, Ring.choose_neg]
      have hi : ((n + 1 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ) - 1 = ((n + (i + 1) : ℕ) : ℤ) := by omega
      rw [hi, Ring.choose_natCast, Units.smul_def, smul_eq_mul,
        Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow (n + (i + 1)) (i + 1)).trans
        (Nat.pow_le_pow_right (by decide) (by omega))

private theorem natAbs_newtonCoeff_le (r s W i : ℕ) :
    (newtonCoeff r s W i).natAbs ≤ 2 ^ i := by
  unfold newtonCoeff
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [← Nat.sum_range_choose]
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> simp [Int.natAbs_mul, Int.natAbs_pow]

/-- A uniform exponential magnitude bound on the Newton interpolation values, before taking
their Möbius transforms. -/
theorem natAbs_residueValue_le (r s W : ℕ) (z : ℤ) :
    (residueValue r s W z).natAbs ≤ 2 ^ (z.natAbs + 7 * W + 1) := by
  unfold residueValue
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (2 * W + 1), 2 ^ (z.natAbs + 5 * W) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ 2 * W := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      have hz := Int.natAbs_add_le z (W : ℤ)
      rw [Int.natAbs_natCast] at hz
      rw [Int.natAbs_mul]
      exact (Nat.mul_le_mul (natAbs_newtonCoeff_le r s W i) (natAbs_choose_le (z + W) i)).trans
        (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    _ = (2 * W + 1) * 2 ^ (z.natAbs + 5 * W) := by simp
    _ ≤ 2 ^ (z.natAbs + 7 * W + 1) := by
      calc
        _ ≤ 2 ^ (2 * W + 1) * 2 ^ (z.natAbs + 5 * W) :=
          Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide)).le
        _ = _ := by rw [← pow_add]; congr 1; omega

end LevelledHE.Lib.Costs

end
