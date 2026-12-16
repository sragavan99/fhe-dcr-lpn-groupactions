module

public import LevelledHE.Defs.Transition
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Finsupp.Weight

/-! Degree bounds in the subset of indicators belonging to a fixed field. -/

@[expose] public section

namespace LevelledHE.Lib.Transition

open MvPolynomial

variable {π : TransitionParams} {R : Type*}

private noncomputable def indicatorWeight (r : ℕ) : (Var π →₀ ℕ) →+ ℕ :=
  Finsupp.weight fun v => if v.r = r then 1 else 0

private theorem indicatorWeight_apply (r : ℕ) (m : Var π →₀ ℕ) :
    indicatorWeight r m = m.sum (fun v e => if v.r = r then e else 0) := by
  simp only [indicatorWeight, Finsupp.weight_apply, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro v _
  split <;> simp_all

theorem fieldDegree_C [CommSemiring R] (z : R) (r : ℕ) :
    fieldDegree (C z : MvPolynomial (Var π) R) r = 0 := by
  classical
  rw [fieldDegree]
  change (AddMonoidAlgebra.single (0 : Var π →₀ ℕ) z).supDegree _ = _
  rw [AddMonoidAlgebra.supDegree_single]
  simp [Finsupp.sum_zero_index]

theorem fieldDegree_sub [CommRing R] (p q : MvPolynomial (Var π) R) (r : ℕ) :
    fieldDegree (p - q) r ≤ max (fieldDegree p r) (fieldDegree q r) :=
  AddMonoidAlgebra.supDegree_sub_le

theorem fieldDegree_sum [CommSemiring R] {ι : Type*}
    (s : Finset ι) (p : ι → MvPolynomial (Var π) R) (r : ℕ) (d : ℕ)
    (h : ∀ i ∈ s, fieldDegree (p i) r ≤ d) :
    fieldDegree (∑ i ∈ s, p i) r ≤ d := by
  exact AddMonoidAlgebra.supDegree_sum_le.trans (Finset.sup_le h)

theorem fieldDegree_mul [CommSemiring R] (p q : MvPolynomial (Var π) R) (r : ℕ) :
    fieldDegree (p * q) r ≤ fieldDegree p r + fieldDegree q r := by
  unfold fieldDegree
  simp_rw [← indicatorWeight_apply]
  exact AddMonoidAlgebra.supDegree_mul_le (map_add (indicatorWeight r))

theorem fieldDegree_prod [CommSemiring R] {ι : Type*}
    (s : Finset ι) (p : ι → MvPolynomial (Var π) R) (r : ℕ) :
    fieldDegree (∏ i ∈ s, p i) r ≤ ∑ i ∈ s, fieldDegree (p i) r := by
  unfold fieldDegree
  simp_rw [← indicatorWeight_apply]
  exact AddMonoidAlgebra.supDegree_prod_le (map_zero (indicatorWeight r))
    (map_add (indicatorWeight r))

theorem fieldDegree_le_totalDegree [CommSemiring R] (p : MvPolynomial (Var π) R) (r : ℕ) :
    fieldDegree p r ≤ p.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  apply le_trans ?_ (le_totalDegree hm)
  refine Finset.sum_le_sum fun v _ => ?_
  change (if v.r = r then m v else 0) ≤ m v
  split <;> simp

theorem fieldDegree_eq_zero_of_vars [CommSemiring R] {p : MvPolynomial (Var π) R}
    {r : ℕ} (h : ∀ v ∈ p.vars, v.r ≠ r) : fieldDegree p r = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun m hm => Finset.sum_eq_zero (fun v hv => ?_) |>.le
  exact ite_eq_right (h v (support_subset_vars_of_mem_support hm hv))

theorem fieldDegree_map_le [CommSemiring R] {S : Type*} [CommSemiring S]
    (g : R →+* S) (p : MvPolynomial (Var π) R) (r : ℕ) :
    fieldDegree (map g p) r ≤ fieldDegree p r :=
  Finset.sup_mono (support_map_subset g p)

end LevelledHE.Lib.Transition

end
