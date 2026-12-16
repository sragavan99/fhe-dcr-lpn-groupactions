module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace LevelledHE.Statements

/-- `lem:primorial`, paper-v2 app_primes.tex at f8b6d4a6. For every integer `x ≥ 1`,
the product of the primes at most `x` is at most `4^{x-1}`. -/
def lem_primorial : Prop :=
  ∀ x : ℕ, 1 ≤ x → ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p ≤ 4 ^ (x - 1)

end LevelledHE.Statements

end
