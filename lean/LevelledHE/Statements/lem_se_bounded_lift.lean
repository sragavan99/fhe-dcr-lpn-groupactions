module

public import LevelledHE.Defs.SE.Transition

@[expose] public section

namespace LevelledHE.Statements

open scoped BigOperators

/-- `lem:se-bounded-lift`, short-exponent write-up s6_read.tex at a7d4e8d8.
The interpolation formula gives an integer polynomial of total degree at most `d/2`.
When every interval event holds for a valid pair at the true point, the integer value is
`Nμ + k + lN²` with the stated carry and winding bounds. -/
def lem_se_bounded_lift : Prop :=
  ∀ lam : ℕ, SE.SetupTests lam →
    let π := (SE.params lam).toTransitionParams
    ∀ pub : SE.TransitionPublic π, SE.IsKeyModulus π pub.N →
    ∀ c : SE.Pair, SE.PairInRange pub.N c → ∀ coins : SE.DecCoins π,
      -- (a)
      (∀ z, LevelledHE.boolEval z (SE.decPoly pub c coins) = SE.decPolyValue pub c coins z) ∧
      (SE.decPoly pub c coins).totalDegree ≤ (∑ r ∈ π.R, 2 * π.W r) ∧
      (∑ r ∈ π.R, 2 * π.W r) = π.d / 2 ∧
      -- (b)
      (∀ (x μ : ℕ), x < 2 ^ π.ell → SE.IsPairPlaintext pub.N x c μ →
        (∀ (P : π.P) (r : π.R), SE.IntervalEvent x r (SE.decRead pub c P r coins)) →
        ∃ k l : ℤ, 0 ≤ k ∧ k < (π.K : ℤ) ∧ |l| ≤ (π.K : ℤ) + 2 ∧
          SE.decPolyValue pub c coins (SE.truePoint x) =
            (pub.N : ℤ) * μ + k + l * (pub.N : ℤ) ^ 2)

end LevelledHE.Statements

end
