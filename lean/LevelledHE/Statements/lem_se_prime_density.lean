module

public import LevelledHE.Defs.SE.Params

@[expose] public section

namespace LevelledHE.Statements

/-- `lem:se-prime-density`, short-exponent write-up s3_params.tex at a7d4e8d8.
The dyadic interval has the given strict prime count and strict prime product bounds.
`b/2` is integral at every power of two in the stated range. -/
def lem_se_prime_density : Prop :=
  ∀ b : ℕ, (∃ k : ℕ, b = 2 ^ k) → 2 ^ 16 ≤ b →
    let primes := (Finset.Ico b (2 * b)).filter Nat.Prime
    (b : ℝ) / (2 * Real.logb 2 (2 * (b : ℝ))) < (primes.card : ℝ) ∧
      2 ^ (b / 2) < ∏ p ∈ primes, p

end LevelledHE.Statements

end
