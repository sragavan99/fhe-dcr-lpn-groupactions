module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace LevelledHE.Statements

/-- `lem:dyadic-primes`, paper-v2 app_primes.tex at f8b6d4a6. For every integer `n ≥ 3`, the
product of the primes in `(n,2n]` is at least `2^{2n/3}/(2n)^{√(2n)+1}`. This is the elementary
estimate of L8 that `lem:prime-counts` uses. -/
def lem_dyadic_primes : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (2 : ℝ) ^ ((2 * n : ℝ) / 3) / (2 * n : ℝ) ^ (Real.sqrt (2 * n) + 1) ≤
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (p : ℝ)

end LevelledHE.Statements

end
