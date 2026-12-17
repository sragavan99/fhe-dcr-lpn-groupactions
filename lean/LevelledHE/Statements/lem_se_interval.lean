module

public import LevelledHE.Defs.SE.ReadProbability

@[expose] public section

namespace LevelledHE.Statements

open scoped BigOperators
open Cslib Cslib.Probability

/-- `lem:se-interval`, short-exponent write-up s6_read.tex at a7d4e8d8.
The single-read estimates are pointwise in the query after conditioning on the past.
The last clause allows up to `m` adaptive reads. The exponent of each potential read is fixed before the
strategy runs. -/
def lem_se_interval : Prop :=
  ∀ lam : ℕ, SE.SetupTests lam →
    let p := SE.params lam
    let π := p.toTransitionParams
    let cappedBound : ℝ := 2 / (p.Xi : ℝ) + (π.ell : ℝ) * (1 / (2 : ℝ) ^ (π.t ^ 2))
    ∀ N : ℕ, SE.IsKeyModulus π N →
      (∀ (x : ℕ), x < 2 ^ π.ell → ∀ c : SE.Pair, SE.PairInRange N c →
        ∀ P ∈ π.P, ∀ r ∈ π.R,
          let Y := SE.liftedRead (π := π) r (SE.checksumWeights π N c P)
          let bad : Set (SE.ReadCoins π r) := {coins | ¬ SE.IntervalEvent x r (Y coins)}
          ((SE.DrawComp.exactEval (SE.drawReadCoins π r)).toOuterMeasure bad).toReal ≤
            SE.readFailureBound π r ∧
          SE.readFailureBound π r ≤ 2 * Real.exp (-2 * (p.A : ℝ)) ∧
          2 * Real.exp (-2 * (p.A : ℝ)) ≤ 2 / (p.Xi : ℝ) ∧
          ((ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins π r))).toOuterMeasure bad).toReal ≤
            cappedBound) ∧
      (∀ (m : ℕ) (x : Fin m → ℕ), (∀ k, x k < 2 ^ π.ell) →
        ∀ S : SE.ReadStrategy π N m,
          (ProbComp.eval (SE.DrawComp.run (S.fails x)) true).toReal ≤ (m : ℝ) * cappedBound)

end LevelledHE.Statements

end
