module

public import LevelledHE.Defs.Amplifier
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# `lem:amplification`

`lem:amplification`, paper-v2 app_amplification.tex at f8b6d4a6.
The prefix test and amplifier are machines with advice (L1).
Under L11′, the amplifier, its size polynomial and the function producing
its advice are chosen after the prefix machine and before any particular advice
or numeric parameters. The advice function receives replacement-rate and
threshold information through the hardwired integers of `cons:amplifier`.

The same amplifier has the pointwise `CloseTo` bound from
`lem:amplifier-size`. This clause ties its law to `cons:amplifier` and
provides the implemented-draw estimate used in the paper's proof.
The signed real-minus-uniform advantage uses the law `𝒟_{τ_η}^m`
and cslib-frontier's `LWE.realGame` and `LWE.randomGame`. The polynomial
sample count used by `lem:prefix` is `256 X^8`, evaluating to
`ampSamples n = (2n)^8`. Its signed advantage lower bound also bounds
the absolute advantage from below.
-/

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Cslib.Probability LevelledHE
open scoped Matrix

/-- `lem:amplification`, paper-v2 app_amplification.tex at f8b6d4a6.
Let `r` be an odd prime and `n ≥ 16` with `r ≤ log² n`, let `τ_η ≤ τ ≤ 1/8` with
`τ̄ ≥ 1/n`, and let `γ ∈ (0, 1]` with `e^{-d/32} ≤ γ/8`. Let `𝒜` have gap at
least `γ` in the prefix experiment, and let `ℬ` be the circuit of `cons:amplifier`. Let `A` be
uniform in `𝔽_r^{m×n}`, `s` uniform in `𝔽_r^n`, `e` of law `𝒟_{τ_η}^m` and `u` uniform in `𝔽_r^m`,
all independent. Then `|ℬ| ≤ π₀(n) γ^{-4} (|𝒜| + 1)` for a polynomial `π₀` that does not depend on
`r, τ, τ_η, γ` or `𝒜`, and, with probabilities over all the variables named and the coins of `ℬ`,
`Pr[ℬ(A, A s + e) = 1] - Pr[ℬ(A, u) = 1] ≥ 0.95 - Δ_amp`, where
`Δ_amp = 2e^{-n^5/75} + 1105 d r^{-n} γ^{-3} + e^{-n^8} + 4|ℬ| 2^{-n}`.

Here `d = 4n+1`, `d₀ = 2n+1`, `m = (2n)^8` (`ampSamples n`), `τ̄ = (1 - 1/r) τ` (`tauBar`), the
gap is that of `𝒜` read at size `k` with advice `a` (`gap`, at rate `τ`), and `Δ_amp` is
`ampDelta r n γ S_ℬ`. For every machine `𝒜` there are a polynomial `π₀`, a machine `ℬ` and an
advice function. It receives `r, n, k, a` and the integers `𝖪`, `𝖳`, `⌊𝖪γ/4⌋` and
`⌊2^n(τ-τ_η)/(1-τ_η)⌋` from `cons:amplifier`. The sample count `m = (2n)^8` is determined
by `n`. For every size bound `S ≥ k` of `𝒜` on the prefix experiment, the resulting advised
`ℬ` has size bound `S_ℬ ≤ π₀(n) γ^{-4} (S + 1)` on the LPN instances. Its output law is
within `2 S_ℬ 2^{-n}` of the exact-draw amplifier on every input, as in `lem:amplifier-size`,
and its signed advantage is at least `0.95 - ampDelta r n γ S_ℬ`.

**Weaker than the paper (declared; the owner's decision L11′):** `π₀` is chosen after `𝒜`,
so it may depend on `𝒜` (its program, schedule and machine), but not on `𝒜`'s advice, the size `k`, the
bound `S` or the parameters `r, n, τ, τ_η, γ`. The paper's `π₀` does not depend on `𝒜` at all: in its
circuit model that is immediate; in the machine model of decision L1 it would need an
explicit-time theorem for running a sub-machine many times, and the only consumer, `lem:prefix`,
applies the lemma to one fixed machine, where a machine-dependent overhead changes nothing.

**Declared weakening under L1 (owner decision L33).** The premise `k ≤ S` charges the
unary size parameter `1^k` of the prefix test, which the amplifier writes on each call.
The prefix proof uses `k = λ` with a polynomial size bound `S(λ) ≥ λ`. -/
def lem_amplification : Prop :=
  ∀ 𝒜 : AdvisedTest, ∃ (π₀ : Polynomial ℕ) (ℬ : AdvisedTest)
    (advice : (r n k reps trials threshold cutoff : ℕ) → List Bool → List Bool),
  ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 →
  ∀ n : ℕ, 16 ≤ n → (r : ℝ) ≤ Real.logb 2 n ^ 2 →
  ∀ τη τ : ℝ, 0 ≤ τη → τη ≤ τ → τ ≤ 1 / 8 → 1 / (n : ℝ) ≤ tauBar r τ →
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32) ≤ γ / 8 →
  ∀ (k : ℕ) (a : List Bool) (S : ℝ),
    γ ≤ gap (𝒜.prefixTest k a r (2 * n + 1) (4 * n + 1)) τ →
    (k : ℝ) ≤ S → 𝒜.SizeAtMostOn k a (Set.range (encPrefixInput r (2 * n + 1) (4 * n + 1))) S →
    let a' := advice r n k (ampReps n γ) (ampTrials γ) (ampThreshold n γ) (ampTopUpCutoff n τη τ) a
    ∃ Sℬ : ℝ,
      -- the size of `ℬ`
      Sℬ ≤ ((π₀.eval n : ℕ) : ℝ) * γ⁻¹ ^ 4 * (S + 1) ∧
      ℬ.SizeAtMostOn n a' (Set.range (encLPNInput r (ampSamples n) n)) Sℬ ∧
      -- `ℬ` realises `cons:amplifier`, with implemented draws (`lem:amplifier-size`)
      (∀ (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r),
        CloseTo (ProbComp.eval (ℬ.atSize n a' (encLPNInput r (ampSamples n) n (A, o))))
          (amplifier r n τη τ γ (𝒜.prefixTest k a r (2 * n + 1) (4 * n + 1)) A o)
          (ENNReal.ofReal (2 * Sℬ * (2 : ℝ) ^ (-(n : ℤ))))) ∧
      -- the advantage of `ℬ`: at least `0.95 - Δ_amp`
      (95 / 100 : ℝ) - ampDelta r n γ Sℬ ≤
        ((LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod r))
            (replacementNoiseVec r τη (ampSamples n))
            (fun A b => ℬ.atSize n a' (encLPNInput r (ampSamples n) n (A, b)))).succProbability :
            ℝ) -
          ((LWE.randomGame
            (fun A b => ℬ.atSize n a' (encLPNInput r (ampSamples n) n (A, b)))).succProbability :
            ℝ)

end LevelledHE.Statements

end
