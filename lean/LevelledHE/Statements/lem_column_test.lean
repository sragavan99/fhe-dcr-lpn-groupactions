module

public import LevelledHE.Defs.Prefix
public import CslibFrontier.Languages.Probabilistic.Notation
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# `lem:column-test`: the column test

`lem:column-test`, paper-v2 app_amplification.tex at f8b6d4a6.

The prefix experiment takes a prime `r`, `n`, `d = 4n+1`, `d₀ = 2n+1` and a replacement rate
`τ ∈ [0, 1]`. The test `𝒜` is a randomized map (`PrefixTest`).
-/

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability LevelledHE

/-- `lem:column-test`, paper-v2 app_amplification.tex at f8b6d4a6.
Let `𝒜` be as in the prefix experiment and `γ ∈ (0, 1]`.
(a) For every `f ∈ 𝔽_r^d` and `i ∈ [d]`: `acc_i(f) = acc(f)` if `f_i = 0`, and `acc_i(f) = acc_*`
if `f_i ≠ 0`.
(b) If the gap of `𝒜` is at least `γ`, then a word of law `𝒟_τ^d` is revealing with probability at
least `γ/2`, and, if moreover `τ ≤ 1/8`, revealing and light with probability at least
`γ/2 - e^{-d/32}`. -/
def lem_column_test : Prop :=
  ∀ (r : ℕ) [Fact r.Prime] (n : ℕ) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
    ∀ (A : PrefixTest r (2 * n + 1) (4 * n + 1)) (γ : ℝ), 0 < γ → γ ≤ 1 →
      -- (a)
      (∀ (f : Fin (4 * n + 1) → ZMod r) (i : Fin (4 * n + 1)),
        (f i = 0 → accCol A i f = acc A f) ∧ (f i ≠ 0 → accCol A i f = accStar A)) ∧
      -- (b)
      (γ ≤ gap A τ →
        γ / 2 ≤ Pr[replacementNoiseVec r τ (4 * n + 1), {f | IsRevealing A γ f}] ∧
          (τ ≤ 1 / 8 →
            γ / 2 - Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32) ≤
              Pr[replacementNoiseVec r τ (4 * n + 1), {f | IsRevealing A γ f ∧ IsLight f}]))

end LevelledHE.Statements

end
