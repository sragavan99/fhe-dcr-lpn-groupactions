module

public import LevelledHE.Defs.SE.Params
public import LevelledHE.Defs.SE.SamplerInstances

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.SE Cslib Cslib.Probability

/-- `lem:se-safe-sampler`, short-exponent write-up s4_samplers.tex at a7d4e8d8.
The procedure and its unconditional support and clock clauses apply to every
nonzero `G`. Hypothesis SP(G) is the eventual density premise inside
this lemma. The standard heuristics predict a lower bound of a positive
constant times `1/k²` for all large `k`. They are consistent with SP(G)
for `G` growing at least as a sufficiently large constant times `k²`.
SP(G) remains unproved in that regime. It is false for `G = 1` because
half of each proposal interval at `k ≥ 3` consists of even numbers greater
than two. `Nat.find` selects the least cutoff meeting the density and size
conditions. -/
def lem_se_safe_sampler : Prop := by
  classical
  exact ∀ G : Polynomial ℕ, G ≠ 0 →
    (PrimeSamplerValidOutputs (safePrimeRun G) ∧
      (∀ t ≥ 3, ∀ p, some p ∈ (ProbComp.eval (safePrimeRun G t)).support → IsSafePrime p) ∧
      ∃ clock, PrimeSamplerRunsInTime (safePrimeRun G) clock) ∧
    ((∃ k₀ : ℕ, ∀ k ≥ k₀, (((G.eval k : ℕ) : ℝ)⁻¹) ≤ safePrimeProposalMass k) →
      ∃ cutoffExists : ∃ n : ℕ, 64 ≤ n ∧ ∀ k ≥ n,
          (((G.eval k : ℕ) : ℝ)⁻¹) ≤ safePrimeProposalMass k ∧ G.eval k ≤ 2 ^ (k - 3),
        let t₀ := Nat.find cutoffExists
        ∃ P : PrimeSampler,
          P.run = safePrimeRun G ∧
          P.lengths = {t | ∃ v : ℕ, t = v ^ 4 ∧ t₀ ≤ t} ∧
          P.CoversFourthPowersFrom t₀ ∧
          P.delta = primeFailureBound ∧ P.epsilon = safePrimeAtomBound G ∧
          P.NegligibleErrors ∧
          ∀ t ∈ P.lengths,
            SuccessfulPrimesUniform (P.run t) (bitSafePrimes t) ∧
            OrderedDistinctPrimesUniform (P.modulusLaw t) (bitSafePrimes t))

end LevelledHE.Statements

end
