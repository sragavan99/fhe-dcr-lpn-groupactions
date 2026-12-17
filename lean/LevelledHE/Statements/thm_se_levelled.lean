module

public import LevelledHE.Defs.SE.LevelledHybrids
public import LevelledHE.Statements.lem_se_efficiency

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability
open LevelledHE.SE

/-- `thm:se-levelled`, short-exponent write-up s0_overview.tex at a7d4e8d8.
The construction and the short-exponent DDH assumption use the same sampler. The pointwise
bounds are on its set of bit lengths, with a separate zero-error clear branch. The concrete
D6 wrapper gives the strict levelled scheme when both sampler bounds are negligible, and at
the uniform instance. The fixed-pair security bounds are those of the raw view. -/
def thm_se_levelled : Prop :=
  ∀ (P : PrimeSampler) (eps : ℝ), (∃ t₁, P.CoversFourthPowersFrom t₁) →
    2 / 3 < eps → eps < 1 → SEDDHAssumption P seT eps →
    let E := levelledScheme P
    LevelledCorrectnessBounds P ∧
    (∀ lam evk C cs, ∀ c ∈ (ProbComp.eval (SE.DrawComp.run
      (levelledEval lam evk C cs))).support, c.length = levelledCiphertextWidth lam) ∧
    levelledCiphertextWidth 1 = 1 ∧
    (∀ lam : ℕ, 2 ≤ lam →
      (levelledCiphertextWidth lam : ℝ) ≤ (2 : ℝ) ^ 23 * Real.logb 2 lam ^ 6) ∧
    (∃ p : Polynomial ℕ, LevelledEfficiencyBounds P p) ∧
    LevelledSecurityBounds P eps ∧
    ((P.NegligibleErrors ∨ P.IsUniform) →
      E.IsLevelledHE levelledSecretWidth levelledCiphertextWidth ∧ E.AnyArityCorrect)

end LevelledHE.Statements

end
