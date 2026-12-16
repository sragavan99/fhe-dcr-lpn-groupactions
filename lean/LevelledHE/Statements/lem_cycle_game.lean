module

public import LevelledHE.Defs.Cycle
public import LevelledHE.Defs.Template

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- `lem:cycle-game`, paper-v2 p1_cycle.tex at f8b6d4a6. At each parameter passing setup, the
capped closed IND-CPA advantage for the fixed challenge bits `0,1` and the exact key-cycle
advantage after reformatting differ by at most twice the explicit sampling error, for any test.
The reverse map is a left inverse on game outputs and the forward map adds exactly `4t` input
bits, the paper's extra input wires. The maps have deterministic polynomial-time certificates
on `(1^t, word)`, which the reductions compose with advised tests (L1). The closed scheme with
the evaluation key public is secure if and only if the exact assumption holds at the same template. -/
def lem_cycle_game : Prop :=
  ∀ (S : LevelledSetup) (εD δ εL : ℝ), 0 < εD → 0 < εL → 0 < δ → δ < 1 →
    IsTemplate εD δ εL S.alpha S.theta S.delta' →
    let closedLaw := fun (lam : ℕ) (b : Bool) =>
      (ProbComp.eval (S.closedView lam b).run).map (encClosedView (S.tp lam))
    (∀ lam, S.Tests lam → ∀ A : List Bool → ProbComp Bool,
      let closedAdv := Game.advantage (distinguishingGame (closedLaw lam false) A)
        (distinguishingGame (closedLaw lam true) A)
      let exactAdv := keyCycleAdvantage S.alpha S.theta S.delta' lam
        (A ∘ keyCycleReformat (S.tp lam).t)
      |(closedAdv : ℝ) - (exactAdv : ℝ)| ≤ 2 * keyCycleSamplingError (S.prm lam) lam) ∧
    (∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      keyCycleSamplingError (S.prm lam) lam ≤ (2 : ℝ) ^ (-((Real.logb 2 lam) ^ 2) / 2)) ∧
    (∀ lam, S.Tests lam → ∀ b, ∀ w ∈ (keyCycleGame S.alpha S.theta S.delta' lam b).support,
      let t := (S.tp lam).t
      keyCycleUnformat t (keyCycleReformat t w) = w ∧
        (keyCycleReformat t w).length = w.length + 4 * t) ∧
    ComputableInPolyTime (fun a : ℕ × List Bool => keyCycleReformat a.1 a.2)
      (encProd encUnary encBits) encBits ∧
    ComputableInPolyTime (fun a : ℕ × List Bool => keyCycleUnformat a.1 a.2)
      (encProd encUnary encBits) encBits ∧
    (NonuniformlyIndistinguishable (fun lam => closedLaw lam false)
      (fun lam => closedLaw lam true) ↔ KeyCycleAssumption S.alpha S.theta S.delta')

end LevelledHE.Statements

end
