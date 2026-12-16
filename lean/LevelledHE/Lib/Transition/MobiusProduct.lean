module

public import LevelledHE.Lib.Transition.Mobius
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finsupp.Order

/-! The index of a product term on the Boolean cube is the union of its two indices. -/

@[expose] public section

namespace LevelledHE.Lib.Transition

open MvPolynomial

private noncomputable def indicatorExponents {σ : Type*} (I : Finset σ) : σ →₀ ℕ :=
  Finsupp.indicator I fun _ _ => 1

private theorem indicatorExponents_support {σ : Type*} [DecidableEq σ] (I : Finset σ) :
    (indicatorExponents I).support = I := by
  ext v
  simp [indicatorExponents, Finsupp.mem_support_iff]

private theorem C_mul_monomialOf {σ R : Type*} [CommRing R] (I : Finset σ) (a : R) :
    C a * monomialOf I = monomial (indicatorExponents I) a := by
  have h : (monomialOf I : MvPolynomial σ R) = monomial (indicatorExponents I) 1 := by
    simpa only [monomialOf, indicatorExponents, pow_one] using
      (prod_X_pow (R := R) (fun _ : σ => 1) I)
  rw [h, C_mul_monomial, mul_one]

/-- The Möbius coefficient of a pointwise product sums the coefficient products over pairs of
indices with the prescribed union. -/
theorem mobiusCoeff_mul {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (F G : (σ → Bool) → R) (I : Finset σ) :
    mobiusCoeff (fun z => F z * G z) I =
      ∑ p ∈ (I.powerset ×ˢ I.powerset).filter (fun p => p.1 ∪ p.2 = I),
        mobiusCoeff F p.1 * mobiusCoeff G p.2 := by
  classical
  let U : Finset (Finset σ) := Finset.univ
  let coefficient (p : Finset σ × Finset σ) := mobiusCoeff F p.1 * mobiusCoeff G p.2
  let exponent (p : Finset σ × Finset σ) := indicatorExponents p.1 + indicatorExponents p.2
  have hmul : multilinearOf F * multilinearOf G =
      ∑ p ∈ U ×ˢ U, monomial (exponent p) (coefficient p) := by
    simp only [multilinearOf, C_mul_monomialOf]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p _
    rw [monomial_mul_monomial]
  have hval (z : σ → Bool) :
      F z * G z = ∑ p ∈ U ×ˢ U, boolEval z (monomial (exponent p) (coefficient p)) := by
    have h := congrArg (boolEval z) hmul
    simpa only [boolEval, map_mul, map_sum,
      show eval (fun v => if z v then 1 else 0) (multilinearOf F) = F z from
        Sanity.Transition.boolEval_multilinearOf_eq F z,
      show eval (fun v => if z v then 1 else 0) (multilinearOf G) = G z from
        Sanity.Transition.boolEval_multilinearOf_eq G z] using h
  conv_lhs =>
    simp only [mobiusCoeff, hval, Finset.mul_sum]
    rw [Finset.sum_comm]
  change (∑ p ∈ U ×ˢ U,
    mobiusCoeff (fun z => boolEval z (monomial (exponent p) (coefficient p))) I) =
      ∑ p ∈ (I.powerset ×ˢ I.powerset).filter (fun p => p.1 ∪ p.2 = I), coefficient p
  simp only [mobiusCoeff_eval_monomial, exponent, Finsupp.support_add_eq_union,
    indicatorExponents_support, ← Finset.sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, U,
    Finset.mem_univ, true_and]
  exact ⟨fun hp => ⟨⟨hp ▸ Finset.subset_union_left, hp ▸ Finset.subset_union_right⟩, hp⟩, And.right⟩

end LevelledHE.Lib.Transition

end
