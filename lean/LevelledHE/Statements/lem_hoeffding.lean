module

public import CslibFrontier.Probability.Product
public import CslibFrontier.Languages.Probabilistic.Notation
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability MeasureTheory ProbabilityTheory

/-- `lem:hoeffding` (paper-v2 prelims.tex at f8b6d4a6).
Let `k ≥ 1` and `σ > 0`, let `Z₁, …, Zₖ` be independent real random variables, each taking
values in an interval of length at most `σ`, and let `S = Z₁ + ⋯ + Zₖ`. For every `Δ > 0`,
`Pr[S - E S ≥ Δ] ≤ exp(-2Δ²/(kσ²))` and `Pr[|S - E S| ≥ Δ] ≤ 2 exp(-2Δ²/(kσ²))`.

The first conjunct gives the same bounds directly for the finite product laws used by the
consumers. The second uses independent random variables on an arbitrary probability space.
An interval bound holds almost surely, which on a finite law means on its support. -/
def lem_hoeffding : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (α : ι → Type) [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (Z : ∀ i, α i → ℝ) (σ : ℝ),
    1 ≤ Fintype.card ι → 0 < σ →
    (∀ i, ∃ a : ℝ, ∀ x ∈ (p i).support, a ≤ Z i x ∧ Z i x ≤ a + σ) →
    ∀ Δ : ℝ, 0 < Δ →
      let S : (∀ i, α i) → ℝ := fun ω => ∑ i, Z i (ω i)
      let ES : ℝ := ∑ ω, (PMF.pi p ω).toReal * S ω
      Pr[PMF.pi p, {ω | Δ ≤ S ω - ES}] ≤
          Real.exp (-(2 * Δ ^ 2) / (Fintype.card ι * σ ^ 2)) ∧
        Pr[PMF.pi p, {ω | Δ ≤ |S ω - ES|}] ≤
          2 * Real.exp (-(2 * Δ ^ 2) / (Fintype.card ι * σ ^ 2))) ∧
  ∀ (ι Ω : Type) [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ι → Ω → ℝ) (σ : ℝ),
    1 ≤ Fintype.card ι → 0 < σ → (∀ i, Measurable (Z i)) → iIndepFun Z μ →
    (∀ i, ∃ a : ℝ, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc a (a + σ)) →
    ∀ Δ : ℝ, 0 < Δ →
      let S : Ω → ℝ := fun ω => ∑ i, Z i ω
      let ES : ℝ := ∫ ω, S ω ∂μ
      μ.real {ω | Δ ≤ S ω - ES} ≤ Real.exp (-(2 * Δ ^ 2) / (Fintype.card ι * σ ^ 2)) ∧
        μ.real {ω | Δ ≤ |S ω - ES|} ≤ 2 * Real.exp (-(2 * Δ ^ 2) / (Fintype.card ι * σ ^ 2))

end LevelledHE.Statements

end
