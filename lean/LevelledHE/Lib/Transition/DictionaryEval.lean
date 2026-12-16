module

public import LevelledHE.Lib.Transition.DictionaryMask
public import LevelledHE.Lib.Transition.FieldDegree
public import LevelledHE.Lib.Transition.Mobius

/-! Discarding all coefficients outside the dictionary preserves evaluation at admissible masks. -/

@[expose] public section

namespace LevelledHE.Lib.Transition

open MvPolynomial

/-- A nonzero Boolean coefficient cannot exceed the polynomial's degree in any field. -/
theorem mobiusCoeff_eval_eq_zero_of_fieldDegree_lt {π : TransitionParams}
    {R : Type*} [CommRing R] (p : MvPolynomial (Var π) R) (I : Finset (Var π))
    (r : ℕ) (hI : fieldDegree p r < (I.filter fun v => v.r = r).card) :
    mobiusCoeff (fun z => boolEval z p) I = 0 := by
  apply mobiusCoeff_eval_eq_zero_of_support_ne
  intro d hd he
  subst I
  apply hI.not_ge
  calc
    (d.support.filter fun v => v.r = r).card =
        ∑ v ∈ d.support.filter (fun v => v.r = r), (1 : ℕ) := by simp
    _ ≤ ∑ v ∈ d.support.filter (fun v => v.r = r), d v :=
      Finset.sum_le_sum (fun v hv => Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hv).1))
    _ = d.sum (fun v n => if v.r = r then n else 0) := by
      rw [Finsupp.sum, Finset.sum_filter]
    _ ≤ fieldDegree p r :=
      Finset.le_sup (f := fun m => m.sum fun v n => if v.r = r then n else 0) hd

/-- Any polynomial of sufficiently small degree in every field agrees with its Boolean dictionary
expansion at the true point of an admissible mask. -/
theorem boolEval_eq_dictionaryPoly {π : TransitionParams} {R : Type*} [CommRing R]
    (p : MvPolynomial (Var π) R) (hdeg : ∀ r ∈ π.R, fieldDegree p r ≤ 4 * π.W r)
    (f : Mask π) (hf : f.Admissible) :
    boolEval (truePoint f) p = boolEval (truePoint f) (dictionaryPoly π (fun z => boolEval z p)) := by
  classical
  let F := fun z => boolEval z p
  have hzero (I : Finset (Var π)) (hI : I ∉ dictionary π) :
      mobiusCoeff F I * boolEval (truePoint f) (monomialOf I : MvPolynomial (Var π) R) = 0 := by
    by_cases hcoeff : mobiusCoeff F I = 0
    · rw [hcoeff, zero_mul]
    have hbound (r : ℕ) (hr : r ∈ π.R) : (I.filter fun v => v.r = r).card ≤ 4 * π.W r := by
      by_contra! h
      exact hcoeff (mobiusCoeff_eval_eq_zero_of_fieldDegree_lt p I r ((hdeg r hr).trans_lt h))
    have hv := (not_not.mp (hI ∘ (mem_dictionary_iff_nonvanishing I hbound).mpr)) f hf
    suffices he : boolEval (truePoint f) (monomialOf I : MvPolynomial (Var π) R) = 0 by
      rw [he, mul_zero]
    rw [boolEval_monomialOf_eq_ite]
    refine ite_eq_right fun htrue => ?_
    rw [boolEval_monomialOf_eq_ite, ite_eq_left htrue] at hv
    exact one_ne_zero hv
  change F (truePoint f) = _
  rw [← Sanity.Transition.boolEval_multilinearOf_eq F (truePoint f)]
  simp only [boolEval, multilinearOf, dictionaryPoly, map_sum, map_mul, eval_C]
  exact (Finset.sum_subset (Finset.subset_univ _) fun I _ hI => hzero I hI).symm

end LevelledHE.Lib.Transition

end
