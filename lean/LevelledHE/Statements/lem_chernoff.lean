module

public import CslibFrontier.Probability.Product
public import CslibFrontier.Languages.Probabilistic.Notation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `lem:chernoff`: Chernoff bounds

The joint law of independent binary random variables is a finite product law `PMF.pi p`.
The mean `E S` is the sum `∑ ω, Pr[ω] S(ω)`, and the power in the upper-tail bound is `Real.rpow`
of a nonnegative base.
-/

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability

/-- `lem:chernoff` (paper-v2 prelims.tex at f8b6d4a6).
Let `Z_1, …, Z_k` be independent random variables with values in `{0,1}` and let
`S = Z_1 + ⋯ + Z_k`.
(a) For every real `Δ > 0` with `Δ ≥ E S`, `Pr[S ≥ Δ] ≤ exp(-E S) (e E S/Δ)^Δ`. For any upper bound
`μ` on `E S` that is at most `Δ`, the bound `Pr[S ≥ Δ] ≤ exp(-μ) (e μ/Δ)^Δ` also holds.
(b) For every real `Δ` with `0 < Δ < E S`, `Pr[|S - E S| ≥ Δ] ≤ 2 exp(-Δ²/(3 E S))`.

The variables are indexed by a finite type `ι` and have values in finite types. Each takes values
in `{0,1}` on the support of `p i`. -/
def lem_chernoff : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (α : ι → Type) [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (Z : ∀ i, α i → ℝ),
    (∀ i, ∀ x ∈ (p i).support, Z i x = 0 ∨ Z i x = 1) →
      let S : (∀ i, α i) → ℝ := fun ω => ∑ i, Z i (ω i)
      let ES : ℝ := ∑ ω, (PMF.pi p ω).toReal * S ω
      -- (a)
      ((∀ Δ : ℝ, 0 < Δ → ES ≤ Δ →
          Pr[PMF.pi p, {ω | Δ ≤ S ω}] ≤ Real.exp (-ES) * (Real.exp 1 * ES / Δ) ^ Δ) ∧
        (∀ Δ μ : ℝ, 0 < Δ → ES ≤ μ → μ ≤ Δ →
          Pr[PMF.pi p, {ω | Δ ≤ S ω}] ≤ Real.exp (-μ) * (Real.exp 1 * μ / Δ) ^ Δ)) ∧
      -- (b)
      (∀ Δ : ℝ, 0 < Δ → Δ < ES →
          Pr[PMF.pi p, {ω | Δ ≤ |S ω - ES|}] ≤ 2 * Real.exp (-(Δ ^ 2 / (3 * ES))))

end LevelledHE.Statements

end
