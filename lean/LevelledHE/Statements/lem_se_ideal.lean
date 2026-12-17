module

public import LevelledHE.Defs.SE.LevelledHybrids

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.SE Cslib.Probability

/-- `lem:se-ideal`, short-exponent write-up s10_security.tex at a7d4e8d8.
At passing tests with `t ∈ P.lengths`, the exact interpretation of the scheme agrees with the
ideal law for the same prime sampler.
After padding the dummy view, the capped view has statistical distance at most
`δ₀ + U 2^(-t²)` from the ideal law. The ideal law is the full hybrid by definition,
and the zero hybrid has the same law for both bits. -/
def lem_se_ideal : Prop :=
  ∀ (P : PrimeSampler) (lam L : ℕ), SE.SetupTests lam →
    let p := SE.params lam
    p.t ∈ P.lengths →
    levelledHybridLaw P lam L false 0 = levelledHybridLaw P lam L true 0 ∧
    ∀ b : Bool,
      (exactLevelledView P lam L b).map (encLevelledView (levelledViewWidth p L)) =
        idealLevelledView P lam L b ∧
      CloseTo (levelledViewLaw P lam L b) (idealLevelledView P lam L b)
        (ENNReal.ofReal (setupError P p.t + p.U L * rangeDrawError p.t))

end LevelledHE.Statements

end
