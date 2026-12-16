module

public import LevelledHE.Defs.Prefix
public import CslibFrontier.Languages.Probabilistic.Notation
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# `lem:batch-reuse`: reuse of one batch

`lem:batch-reuse`, paper-v2 app_amplification.tex at f8b6d4a6.

The setting fixes a prime `r`. This lemma takes its own `d ≥ 1` and `m`. The weight of `e` is
`hammingNorm e`, and `τ̄ = (1 - 1/r) τ` is `tauBar r τ`. The law `reusedWord r d m e` draws a
uniform embedding `Fin d ↪ Fin m` for the ordered distinct indices. The independent product of
`d` laws `uniformNonzero` gives the multipliers, with mutual independence of the whole tuple
and each multiplier. The point masses of this joint draw are checked by `trialDraw_apply` and
`reusedWord_pushforward` in `Sanity/Amplifier.lean`.
-/

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability LevelledHE

/-- `lem:batch-reuse`, paper-v2 app_amplification.tex at f8b6d4a6.
Let `0 < τ ≤ 1/8`, let `d ≥ 1`, and let `m ≥ 16 d²/τ̄`. Let `e ∈ 𝔽_r^m` have `K`
non-zero coordinates, where `|K - τ̄ m| ≤ τ̄ m/(16 d)`. Draw an ordered tuple `(i_1, …, i_d)` of
distinct indices in `{1, …, m}`, uniform among all such tuples, and `ϖ_1, …, ϖ_d` uniform in
`𝔽_r ∖ {0}`, such that the tuple, as one random variable, and the `d` multipliers `ϖ_𝔦` are
mutually independent; let `f = (ϖ_𝔦 e_{i_𝔦})_{1 ≤ 𝔦 ≤ d}`. Then for every `f₀ ∈ 𝔽_r^d`,
`Pr[f = f₀] ≥ (3/4) Pr_{𝒟_τ^d}[f₀]`. Moreover, if `e` has law `𝒟_τ^m`, then `e` violates the
hypothesis on `wt(e)`, `|K - τ̄ m| > τ̄ m/(16 d)`, with probability at most `2 exp(-τ̄ m/(768 d²))`.

Both parts share the hypotheses on `τ`, `d` and `m`. -/
def lem_batch_reuse : Prop :=
  ∀ (r : ℕ) [Fact r.Prime] (τ : ℝ), 0 < τ → τ ≤ 1 / 8 →
    ∀ d : ℕ, 1 ≤ d → ∀ m : ℕ, 16 * (d : ℝ) ^ 2 / tauBar r τ ≤ m →
      (∀ e : Fin m → ZMod r,
        |(hammingNorm e : ℝ) - tauBar r τ * m| ≤ tauBar r τ * m / (16 * d) →
        ∀ f₀ : Fin d → ZMod r,
          3 / 4 * (replacementNoiseVec r τ d f₀).toReal ≤ (reusedWord r d m e f₀).toReal) ∧
      Pr[replacementNoiseVec r τ m,
          {e | tauBar r τ * m / (16 * d) < |(hammingNorm e : ℝ) - tauBar r τ * m|}] ≤
        2 * Real.exp (-(tauBar r τ * m) / (768 * (d : ℝ) ^ 2))

end LevelledHE.Statements

end
