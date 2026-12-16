module

public import LevelledHE.Statements.lem_poly
public import LevelledHE.Lib.Transition.DictionaryEval
public import LevelledHE.Lib.Transition.MobiusProduct

/-! Nonvanishing terms, restriction to the dictionary, and Boolean coefficient multiplication. -/

@[expose] public section

namespace LevelledHE

open Lib.Transition

private theorem dictionary_expansion_agrees {π : TransitionParams} {R : Type*} [CommRing R]
    (F : (Var π → Bool) → R)
    (hdeg : ∀ r ∈ π.R, fieldDegree (multilinearOf F) r ≤ 4 * π.W r)
    (f : Mask π) (hf : f.Admissible) :
    F (truePoint f) = boolEval (truePoint f) (dictionaryPoly π F) := by
  simpa only [Sanity.Transition.boolEval_multilinearOf_eq] using
    boolEval_eq_dictionaryPoly (multilinearOf F) hdeg f hf

theorem lem_poly : Statements.lem_poly := by
  intro π
  refine ⟨⟨vanishing_monomial_iff, fun _ _ => vanishing_monomial_mono,
    mem_dictionary_iff_nonvanishing⟩, ⟨dictionary_expansion_agrees, dictionary_expansion_agrees⟩, ?_⟩
  intro R _ F G I
  refine ⟨mobiusCoeff_mul F G I, ?_⟩
  intro hI p hp
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  exact ⟨fun hv => hI (vanishing_monomial_mono (Finset.mem_powerset.mp hp₁) hv),
    fun hv => hI (vanishing_monomial_mono (Finset.mem_powerset.mp hp₂) hv)⟩

end LevelledHE

end
