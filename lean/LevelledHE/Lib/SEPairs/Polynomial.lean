module

public import LevelledHE.Defs.SE.Transition
public import LevelledHE.Lib.Transition.Mobius
public import LevelledHE.Lib.GRead.Dictionary

@[expose] public section

namespace LevelledHE.Lib.SEPairs

open MvPolynomial
open scoped BigOperators

variable {σ R : Type*} [DecidableEq σ] [CommRing R]

private noncomputable def exponents (I : Finset σ) : σ →₀ ℕ :=
  Finsupp.indicator I fun _ _ => 1

private theorem exponents_support (I : Finset σ) : (exponents I).support = I := by
  ext v
  simp [exponents, Finsupp.mem_support_iff]

private theorem exponents_sum (I : Finset σ) : (exponents I).sum (fun _ n => n) = I.card := by
  rw [Finsupp.sum, exponents_support]
  simp [exponents, Finsupp.indicator_apply]

private theorem exponents_injective : Function.Injective (exponents (σ := σ)) :=
  fun _ _ h => by simpa only [exponents_support] using congrArg Finsupp.support h

omit [DecidableEq σ] in
private theorem monomialOf_eq_monomial (J : Finset σ) :
    (monomialOf J : MvPolynomial σ R) = monomial (exponents J) 1 := by
  simpa only [monomialOf, exponents, pow_one] using
    (prod_X_pow (R := R) (fun _ : σ => 1) J)

private theorem coeff_multilinearOf_exponents [Fintype σ] (F : (σ → Bool) → R) (I : Finset σ) :
    (multilinearOf F).coeff (exponents I) = mobiusCoeff F I := by
  simp only [multilinearOf, monomialOf_eq_monomial, coeff_sum, C_mul_monomial, mul_one, coeff_monomial,
    exponents_injective.eq_iff]
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJI
    simp [hJI]
  · simp

/-- Degree bounds control which coefficients of the Boolean-cube expansion can be nonzero.
The coefficient calculation follows the selected-coefficient calculation of the Part I read machine. -/
theorem mobiusCoeff_eq_zero_of_degree_lt [Fintype σ] (F : (σ → Bool) → R) (I : Finset σ)
    (hI : (multilinearOf F).totalDegree < I.card) : mobiusCoeff F I = 0 := by
  rw [← coeff_multilinearOf_exponents]
  apply coeff_eq_zero_of_totalDegree_lt
  change _ < (exponents I).sum (fun _ n => n)
  rwa [exponents_sum]

omit [DecidableEq σ] in
private theorem card_le_totalDegree_of_mem_support (p : MvPolynomial σ R) (d : σ →₀ ℕ)
    (hd : d ∈ p.support) : d.support.card ≤ p.totalDegree := by
  calc
    d.support.card = ∑ v ∈ d.support, (1 : ℕ) := by simp
    _ ≤ ∑ v ∈ d.support, d v :=
      Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    _ ≤ p.totalDegree := le_totalDegree hd

/-- Multilinearization preserves a total degree bound. This follows Part I's
`Lib.Transition.mobiusCoeff_eval_eq_zero_of_support_ne`, using total rather than field degree. -/
theorem totalDegree_multilinearOf_eval_le [Fintype σ] (p : MvPolynomial σ R) :
    (multilinearOf fun z => boolEval z p).totalDegree ≤ p.totalDegree := by
  unfold multilinearOf
  apply totalDegree_finsetSum_le
  intro I _
  by_cases hI : I.card ≤ p.totalDegree
  · calc
      _ ≤ (C (mobiusCoeff (fun z => boolEval z p) I) : MvPolynomial σ R).totalDegree +
          (monomialOf I : MvPolynomial σ R).totalDegree := totalDegree_mul _ _
      _ ≤ I.card := by
        rw [totalDegree_C, zero_add, monomialOf_eq_monomial, ← exponents_sum]
        exact totalDegree_monomial_le _ _
      _ ≤ p.totalDegree := hI
  · have hzero : mobiusCoeff (fun z => boolEval z p) I = 0 := by
      apply Transition.mobiusCoeff_eval_eq_zero_of_support_ne
      intro d hd he
      exact hI (he ▸ card_le_totalDegree_of_mem_support p d hd)
    simp [hzero]

/-- Evaluate the Möbius expansion using only the degree-bounded dictionary.
This follows the finite-sum restriction in Part I's `Lib.Transition.boolEval_eq_dictionaryPoly`. -/
theorem eq_dictionaryValue {π : SE.TransitionParams} (F : (SE.Var π → Bool) → R)
    (hF : (multilinearOf F).totalDegree ≤ π.d) (z : SE.Var π → Bool) :
    F z = SE.dictionaryValue (π := π) F z := by
  conv_lhs => rw [← Sanity.Transition.boolEval_multilinearOf_eq F z]
  simp only [SE.dictionaryValue, boolEval, multilinearOf, monomialOf, map_sum, map_mul,
    map_prod, eval_C, eval_X]
  refine (Finset.sum_subset (Finset.subset_univ _) fun I _ hI => ?_).symm
  have hcard : π.d < I.card := lt_of_not_ge (hI ∘ GRead.mem_monomialDictionary.mpr)
  rw [mobiusCoeff_eq_zero_of_degree_lt F I (hF.trans_lt hcard), zero_mul]

end LevelledHE.Lib.SEPairs

end
