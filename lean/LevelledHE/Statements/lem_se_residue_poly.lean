module

public import LevelledHE.Defs.SE.Transition

@[expose] public section

namespace LevelledHE.Statements

open scoped BigOperators

/-- `lem:se-residue-poly`, short-exponent write-up s6_read.tex at a7d4e8d8.
Lift coefficients are centred with exact coins. Every coin choice gives the checksum
congruence on the whole cube, and interpolation gives the residue indicator at every point
in the interval. The coefficients are integers by the polynomial type. -/
def lem_se_residue_poly : Prop :=
  ∀ lam : ℕ, SE.SetupTests lam →
    let π := (SE.params lam).toTransitionParams
    ∀ N : ℕ, SE.IsKeyModulus π N → ∀ c : SE.Pair, SE.PairInRange N c →
    ∀ P ∈ π.P, ∀ r ∈ π.R, ∀ j < r,
      let weights := SE.checksumWeights π N c P
      let κ (i : SE.Var π) := weights i.succ % r
      let Y := SE.liftedRead (π := π) r weights
      -- (a)
      (∀ (i : SE.Var π) (u : ℕ), u < r →
        let k := LevelledHE.liftCoeff r (κ i) u
        (k = (κ i : ℤ) - r ∨ k = (κ i : ℤ)) ∧ k ≡ (κ i : ℤ) [ZMOD (r : ℤ)]) ∧
      (∀ i : SE.Var π, ∑ u ∈ Finset.range r, LevelledHE.liftCoeff r (κ i) u = 0) ∧
      (∀ (coins : SE.ReadCoins π r) (z : SE.Var π → Bool),
        LevelledHE.boolEval z (Y coins) = SE.liftedValue r weights coins z ∧
        LevelledHE.boolEval z (Y coins) ≡ (SE.checksum π N c P z : ℤ) [ZMOD (r : ℤ)]) ∧
      -- (b)
      (∀ coins : SE.ReadCoins π r,
        let chi := SE.residuePoly π r j (Y coins)
        chi.totalDegree ≤ 2 * π.W r ∧
        ∀ z : SE.Var π → Bool, |LevelledHE.boolEval z (Y coins)| ≤ (π.W r : ℤ) →
          LevelledHE.boolEval z chi =
            if LevelledHE.boolEval z (Y coins) ≡ (j : ℤ) [ZMOD (r : ℤ)] then 1 else 0) ∧
      -- (c)
      (∀ (x : ℕ), x < 2 ^ π.ell → ∀ coins : SE.ReadCoins π r, SE.IntervalEvent x r (Y coins) →
        let z := SE.truePoint x
        LevelledHE.boolEval z (SE.residuePoly π r j (Y coins)) =
          if (SE.checksum π N c P z : ℤ) ≡ (j : ℤ) [ZMOD (r : ℤ)] then 1 else 0)

end LevelledHE.Statements

end
