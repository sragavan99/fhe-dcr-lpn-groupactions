module

public import LevelledHE.Sanity.Transition

/-! Möbius coefficients of polynomial evaluations on the Boolean cube.

The monomial calculation adapts the first version's `LevelledHE.Lib.Slots.SlotPolynomial`. -/

@[expose] public section

namespace LevelledHE.Lib.Transition

open MvPolynomial

private theorem eval_monomial_indicator {σ R : Type*} [DecidableEq σ] [CommRing R]
    (d : σ →₀ ℕ) (a : R) (S : Finset σ) :
    boolEval (indicatorPoint S) (monomial d a) = if d.support ⊆ S then a else 0 := by
  rw [boolEval, eval_monomial]
  simp only [Finsupp.prod, indicatorPoint, decide_eq_true_eq]
  by_cases hS : d.support ⊆ S
  · rw [ite_eq_left hS, Finset.prod_eq_one, mul_one]
    intro v hv
    simp [hS hv]
  · obtain ⟨v, hv, hva⟩ := Finset.not_subset.mp hS
    have hd : d v ≠ 0 := Finsupp.mem_support_iff.mp hv
    rw [ite_eq_right hS, Finset.prod_eq_zero hv, mul_zero]
    simp [hva, zero_pow hd]

theorem mobiusCoeff_eval_monomial {σ R : Type*} [DecidableEq σ] [CommRing R]
    (d : σ →₀ ℕ) (a : R) (I : Finset σ) :
    mobiusCoeff (fun z => boolEval z (monomial d a)) I = if d.support = I then a else 0 := by
  simp only [mobiusCoeff, eval_monomial_indicator, mul_ite, mul_zero, ← Finset.sum_filter]
  by_cases hI : d.support ⊆ I
  · rw [← Finset.sum_mul]
    have hneg (S : Finset σ) (hS : S ∈ I.powerset.filter (fun S => d.support ⊆ S)) :
        (-1 : R) ^ (I \ S).card =
          (-1) ^ (I \ d.support).card * (-1) ^ (S \ d.support).card := by
      obtain ⟨hsi, hds⟩ := Finset.mem_filter.mp hS
      have h₁ := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hsi)
      have h₂ := Finset.card_sdiff_add_card_eq_card hds
      have h₃ := Finset.card_sdiff_add_card_eq_card hI
      have hcard : (I \ S).card + (S \ d.support).card = (I \ d.support).card := by omega
      rw [← hcard, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [Finset.sum_congr rfl hneg, ← Finset.mul_sum,
      Sanity.Transition.sum_between_neg_one_pow (R := R) I d.support hI]
    split_ifs with heq
    · simp [heq]
    · simp
  · have hEmpty : I.powerset.filter (fun S => d.support ⊆ S) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hSI, hds⟩ := Finset.mem_filter.mp hS
      exact hI (hds.trans (Finset.mem_powerset.mp hSI))
    rw [hEmpty, Finset.sum_empty, ite_eq_right (fun h => hI h.le)]

/-- Only polynomial monomials with support exactly `I` contribute to the Boolean coefficient on
`I`; exponents greater than one do not affect the Boolean evaluation. -/
theorem mobiusCoeff_eval_eq_zero_of_support_ne {σ R : Type*} [DecidableEq σ] [CommRing R]
    (p : MvPolynomial σ R) (I : Finset σ) (hI : ∀ d ∈ p.support, d.support ≠ I) :
    mobiusCoeff (fun z => boolEval z p) I = 0 := by
  classical
  have hp (z : σ → Bool) :
      boolEval z p = ∑ d ∈ p.support, boolEval z (monomial d (p.coeff d)) := by
    conv_lhs => rw [p.as_sum]
    exact map_sum _ _ _
  simp only [mobiusCoeff, hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd => ?_
  change mobiusCoeff (fun z => boolEval z (monomial d (p.coeff d))) I = 0
  rw [mobiusCoeff_eval_monomial, ite_eq_right (hI d hd)]

end LevelledHE.Lib.Transition

end
