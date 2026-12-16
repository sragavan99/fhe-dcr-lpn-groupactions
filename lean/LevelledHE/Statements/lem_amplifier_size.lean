module

public import LevelledHE.Defs.Amplifier
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# `lem:amplifier-size`

`lem:amplifier-size`, paper-v2 app_amplification.tex at f8b6d4a6.
`AdvisedTest.SizeAtMostOn` bounds the advice and steps of each
machine on its encoded inputs (L1).

L19 allows the polynomial `π₀` to depend on the prefix test's machine.
The prefix advice, size parameters and replacement rates are quantified after
`π₀`. The amplifier's advice is a function of the prefix advice, the integer
parameters `r, n, k`, and the construction's repetitions, trials, threshold
and cutoff. Its pointwise `CloseTo` bound is equivalent
to a bound on the difference of acceptance probabilities for Boolean
outputs. It compares the implemented output law with the exact-draw
law of `amplifier`. The hypothesis on the gap appears in
`lem:amplification`; the size bound applies to any prefix test.
-/

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability LevelledHE
open scoped Matrix

/-- `lem:amplifier-size`, paper-v2 app_amplification.tex at f8b6d4a6.
In `cons:amplifier`, let `r ≤ n` and `e^{-d/32} ≤ γ/8`. Then
`|ℬ| ≤ π₀(n) γ^{-4} (|𝒜| + 1)` for a polynomial `π₀` that does not depend on `r, τ, τ_η, γ` or `𝒜`;
and on every input, each acceptance probability of `ℬ` is within `2|ℬ| 2^{-n}` of its value with
exact draws and coins.

Here `cons:amplifier` has `r` an odd prime, `n ≥ 16`, `d = 4n+1`, `d₀ = 2n+1`, replacement rates
`0 ≤ τ_η ≤ τ < 1`, `γ ∈ (0, 1]` and `𝒜` a test of the prefix experiment, read at size `k` with
advice `a`. For every machine `𝒜` there are a polynomial `π₀`, a machine `ℬ` and an advice
function. The function receives `r, n, k, a` and the integers `𝖪`, `𝖳`, `⌊𝖪γ/4⌋` and
`⌊2^n(τ-τ_η)/(1-τ_η)⌋` from `cons:amplifier`. The sample count `m = (2n)^8` is determined
by `n`. For all such parameters, every size bound `S ≥ k` of `𝒜` on the prefix experiment
gives a size bound `S_ℬ ≤ π₀(n) γ^{-4} (S + 1)` for `ℬ` with the resulting advice on the
encoded LPN instances. On every input `(A, o)` its output law is within `2 S_ℬ 2^{-n}`
of `amplifier r n τ_η τ γ 𝒜 A o` with exact draws.

**Weaker than the paper (declared; decision L19, L11′ extended):** `π₀` is chosen after `𝒜` and may
depend on its machine, not on its advice, `k`, `S` or the parameters.

**Declared weakening under L1 (owner decision L33).** The premise `k ≤ S` charges the
unary size parameter `1^k` of the prefix test, which the amplifier writes on each call.
The prefix proof uses `k = λ` with a polynomial size bound `S(λ) ≥ λ`. -/
def lem_amplifier_size : Prop :=
  ∀ 𝒜 : AdvisedTest, ∃ (π₀ : Polynomial ℕ) (ℬ : AdvisedTest)
    (advice : (r n k reps trials threshold cutoff : ℕ) → List Bool → List Bool),
  ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 →
  ∀ n : ℕ, 16 ≤ n → r ≤ n →
  ∀ τη τ : ℝ, 0 ≤ τη → τη ≤ τ → τ < 1 →
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32) ≤ γ / 8 →
  ∀ (k : ℕ) (a : List Bool) (S : ℝ),
    (k : ℝ) ≤ S → 𝒜.SizeAtMostOn k a (Set.range (encPrefixInput r (2 * n + 1) (4 * n + 1))) S →
    let a' := advice r n k (ampReps n γ) (ampTrials γ) (ampThreshold n γ) (ampTopUpCutoff n τη τ) a
    ∃ Sℬ : ℝ,
      -- the size of `ℬ`
      Sℬ ≤ ((π₀.eval n : ℕ) : ℝ) * γ⁻¹ ^ 4 * (S + 1) ∧
      ℬ.SizeAtMostOn n a' (Set.range (encLPNInput r (ampSamples n) n)) Sℬ ∧
      -- the implemented draws and coins: within `2|ℬ|2^{-n}` of exact draws and coins
      (∀ (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r),
        CloseTo (ProbComp.eval (ℬ.atSize n a' (encLPNInput r (ampSamples n) n (A, o))))
          (amplifier r n τη τ γ (𝒜.prefixTest k a r (2 * n + 1) (4 * n + 1)) A o)
          (ENNReal.ofReal (2 * Sℬ * (2 : ℝ) ^ (-(n : ℤ)))))

end LevelledHE.Statements

end
