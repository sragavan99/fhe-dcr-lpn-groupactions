module

public import LevelledHE.Defs.Amend.SecurityDraws
public import LevelledHE.Defs.Template
public import Cslib.Crypto.Negligible
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-- `lem:exact-draws`, paper-v2 p1_security.tex at f625dadd.
For a polynomially bounded depth family, the capped view is within negligible statistical
distance of the exact view for both challenge bits. Any program making the stated number of
prime, unit and field draws satisfies the same kind of comparison with its exact run, with
any fallback on exhaustion. For a given polynomial request bound, the error bound is uniform
over the simulator programs and their outputs. The bounds apply where the parameter tests pass. -/
def lem_exact_draws : Prop :=
  ∀ (εD δ εL : ℝ) (S : LevelledSetup), IsTemplate εD δ εL S.alpha S.theta S.delta' →
    ∀ (L : ℕ → ℕ), PolynomiallyBounded L →
    (∃ loss : ℕ → ℝ≥0, Negligible loss ∧
      ∀ lam, S.Tests lam → ∀ b : Bool,
        let view := S.view lam (L lam) b
        CloseTo (ProbComp.eval view.run) view.exactEval (loss lam : ℝ≥0∞)) ∧
    (∀ p : Polynomial ℕ, ∃ loss : ℕ → ℝ≥0, Negligible loss ∧
      ∀ lam, S.Tests lam → ∀ (α : Type) (sim : DrawComp α),
        let P := S.prm lam
        SecurityDrawsAtMost P.t (logLam lam) sim (2 * (L lam + 1) * (P.Gamma + 1)) (p.eval lam) →
        CloseTo (ProbComp.eval sim.run) sim.exactEval (loss lam : ℝ≥0∞))

end LevelledHE.Statements

end
