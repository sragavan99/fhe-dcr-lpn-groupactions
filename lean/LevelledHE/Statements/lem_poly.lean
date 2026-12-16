module

public import LevelledHE.Defs.Transition

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE

/-- `lem:poly` (paper-v2 p1_read.tex at f8b6d4a6).
(a) An indicator set vanishes on every admissible mask exactly when it repeats a coordinate or
exceeds a field's weight cap. Vanishing is inherited by supersets. Within the per-field degree
bounds, the dictionary consists exactly of the nonvanishing sets.
(b) A function whose multilinear polynomial has degree at most `4W_r` in each field agrees at the
true point of every admissible mask with its dictionary-restricted Möbius expansion.
(c) The Möbius coefficient of a product at `I` is the sum over all pairs with union `I`. If `I`
does not vanish, then neither member of any such pair vanishes.

Decision L30 keeps all transition parameter values and the named dictionary restriction in (b).
The restriction formula is stated over both integers and rationals. -/
def lem_poly : Prop :=
  ∀ π : TransitionParams,
    let vanishes (I : Finset (Var π)) : Prop :=
      ∀ f : Mask π, f.Admissible → boolEval (truePoint f) (monomialOf I) = (0 : ℤ)
    let agrees (R : Type) [CommRing R] (F : (Var π → Bool) → R) : Prop :=
      (∀ r ∈ π.R, fieldDegree (multilinearOf F) r ≤ 4 * π.W r) →
      ∀ f : Mask π, f.Admissible →
        F (truePoint f) = boolEval (truePoint f) (dictionaryPoly π F)
    -- (a)
    ((∀ I, vanishes I ↔ ∃ r ∈ π.R,
        (∃ v ∈ I, ∃ u ∈ I, v.r = r ∧ u.r = r ∧ v.j = u.j ∧ v ≠ u) ∨
          π.w r < (I.filter fun v => v.r = r).card) ∧
      (∀ I J, I ⊆ J → vanishes I → vanishes J) ∧
      ∀ I, (∀ r ∈ π.R, (I.filter fun v => v.r = r).card ≤ 4 * π.W r) →
        (I ∈ dictionary π ↔ ¬ vanishes I)) ∧
    -- (b)
    ((∀ F, agrees ℤ F) ∧ (∀ F, agrees ℚ F)) ∧
    -- (c)
    ∀ (R : Type) [CommRing R] (F₁ F₂ : (Var π → Bool) → R) (I : Finset (Var π)),
      let pairs := (I.powerset ×ˢ I.powerset).filter fun p => p.1 ∪ p.2 = I
      mobiusCoeff (fun z => F₁ z * F₂ z) I =
          ∑ p ∈ pairs, mobiusCoeff F₁ p.1 * mobiusCoeff F₂ p.2 ∧
        (¬ vanishes I → ∀ p ∈ pairs, ¬ vanishes p.1 ∧ ¬ vanishes p.2)

end LevelledHE.Statements

end
