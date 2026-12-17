module

public import LevelledHE.Statements.lem_se_poly
public import LevelledHE.Lib.SEPairs.Polynomial

@[expose] public section

namespace LevelledHE

open Lib.SEPairs MvPolynomial

theorem lem_se_poly : Statements.lem_se_poly := by
  refine ⟨?_, ?_, ?_⟩
  · intro ell D F hF
    refine ⟨(totalDegree_multilinearOf_eval_le F).trans hF, ?_⟩
    intro hint I
    choose value hvalue using hint
    refine ⟨∑ J ∈ I.powerset, (-1 : ℤ) ^ (I \ J).card * value (indicatorPoint J), ?_⟩
    simp only [mobiusCoeff, hvalue, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
  · intro π F hF
    refine ⟨eq_dictionaryValue F hF, ?_, ?_⟩
    · intro I hI J hJ
      exact Lib.GRead.mem_monomialDictionary.mpr
        ((Finset.card_le_card hJ).trans (Lib.GRead.mem_monomialDictionary.mp hI))
    · intro I _ G h
      apply Finset.sum_congr rfl
      intro J hJ
      rw [h J (Finset.mem_powerset.mp hJ)]
  · intro ell D₁ D₂ F₁ F₂ h₁ h₂
    have h (z : Fin ell → Bool) :
        boolEval z (multilinearOf F₁ * multilinearOf F₂) = F₁ z * F₂ z := by
      simpa only [boolEval, map_mul] using
        congrArg₂ (· * ·) (Sanity.Transition.boolEval_multilinearOf_eq F₁ z)
          (Sanity.Transition.boolEval_multilinearOf_eq F₂ z)
    simp_rw [← h]
    exact (totalDegree_multilinearOf_eval_le _).trans
      ((totalDegree_mul _ _).trans (Nat.add_le_add h₁ h₂))

end LevelledHE

end
