module

public import LevelledHE.Defs.SE.Transition

@[expose] public section

namespace LevelledHE.Statements

open scoped BigOperators

/-- `lem:se-poly`, short-exponent write-up s6_read.tex at a7d4e8d8.
Multilinearisation does not increase total degree, and integer-valued polynomials have
integer Möbius coefficients. A polynomial of degree at most `d` agrees with its dictionary
expansion. The coefficient at a dictionary set uses just values at subsets, which are also
in the dictionary. Clause (c) adds degree bounds under multiplication, giving
the bounds `d/2` for a decryption polynomial and `d` for a NAND slot. -/
def lem_se_poly : Prop :=
  -- (a)
  (∀ (ell D : ℕ) (F : MvPolynomial (Fin ell) ℚ), F.totalDegree ≤ D →
    let f := fun z => LevelledHE.boolEval z F
    (LevelledHE.multilinearOf f).totalDegree ≤ D ∧
      ((∀ z, ∃ a : ℤ, f z = (a : ℚ)) →
        ∀ I, ∃ a : ℤ, LevelledHE.mobiusCoeff f I = (a : ℚ))) ∧
  -- (b)
  (∀ (π : SE.TransitionParams) (F : (SE.Var π → Bool) → ℚ),
    (LevelledHE.multilinearOf F).totalDegree ≤ π.d →
    (∀ z, F z = SE.dictionaryValue (π := π) F z) ∧
    (∀ I ∈ SE.dictionary π, ∀ I' ⊆ I, I' ∈ SE.dictionary π) ∧
    (∀ I ∈ SE.dictionary π, ∀ G : (SE.Var π → Bool) → ℚ,
      (∀ I' ⊆ I, F (LevelledHE.indicatorPoint I') = G (LevelledHE.indicatorPoint I')) →
      LevelledHE.mobiusCoeff F I = LevelledHE.mobiusCoeff G I)) ∧
  -- (c)
  (∀ (ell D₁ D₂ : ℕ) (F₁ F₂ : (Fin ell → Bool) → ℚ),
    (LevelledHE.multilinearOf F₁).totalDegree ≤ D₁ →
    (LevelledHE.multilinearOf F₂).totalDegree ≤ D₂ →
    (LevelledHE.multilinearOf fun z => F₁ z * F₂ z).totalDegree ≤ D₁ + D₂)

end LevelledHE.Statements

end
