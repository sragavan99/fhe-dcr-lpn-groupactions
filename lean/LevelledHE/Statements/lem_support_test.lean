module

public import LevelledHE.Defs.Prefix
public import CslibFrontier.Languages.Probabilistic.Notation
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# `lem:support-test`

`lem:support-test`, paper-v2 app_amplification.tex at f8b6d4a6.
The lemma takes an odd prime `r` and a prefix experiment with
`d = 4n+1`, `d₀ = 2n+1` and replacement rate `τ ∈ [0, 1]`.
The event `o ≠ some f` includes any wrong word and the failure
output `none`. The law first draws the full-rank syndrome matrix
`G`, then runs the support test with fresh coins conditional on `G`.
-/

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability LevelledHE
open scoped Matrix

/-- `lem:support-test`, paper-v2 app_amplification.tex at f8b6d4a6.
Let `r` be an odd prime, let `𝒜` have gap at least `γ ∈ (0, 1]` in the prefix experiment
(`τ ∈ [0, 1]`), let `f ∈ 𝔽_r^d` be revealing and light, and let `G` be uniform
among the `(3n+1) × d` matrices of rank `3n+1`. Let `κ ≥ 1`, and let `â_*` be a number with `|â_* - acc_*| ≤ γ/16`. On input
`(G, G f, â_*)`, the support test (with parameters `𝒜`, `κ`, `γ`) outputs `f` except with
probability at most `(64 d γ^{-2} + 1) r^{-n} + 2 d e^{-κγ²/128}`, over `G` and its coins. -/
def lem_support_test : Prop :=
  ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 → ∀ (n : ℕ) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
    ∀ (A : PrefixTest r (2 * n + 1) (4 * n + 1)) (γ : ℝ), 0 < γ → γ ≤ 1 → γ ≤ gap A τ →
    ∀ f : Fin (4 * n + 1) → ZMod r, IsRevealing A γ f → IsLight f →
    ∀ κ : ℕ, 1 ≤ κ → ∀ aStar : ℝ, |aStar - accStar A| ≤ γ / 16 →
      Pr[(uniformRankMatrix r (3 * n + 1) (4 * n + 1) (3 * n + 1)).bind fun G =>
          supportTest A κ γ aStar G (G *ᵥ f), {o | o ≠ some f}] ≤
        (64 * ((4 * n + 1 : ℕ) : ℝ) * γ⁻¹ ^ 2 + 1) * (r : ℝ) ^ (-(n : ℤ)) +
          2 * ((4 * n + 1 : ℕ) : ℝ) * Real.exp (-((κ : ℝ) * γ ^ 2) / 128)

end LevelledHE.Statements

end
