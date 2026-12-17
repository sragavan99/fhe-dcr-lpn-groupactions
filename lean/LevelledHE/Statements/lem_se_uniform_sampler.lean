module

public import LevelledHE.Defs.SE.Params
public import LevelledHE.Defs.SE.SamplerInstances
public import LevelledHE.Defs.Assumptions

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.SE Cslib Cslib.Probability

/-- `lem:se-uniform-sampler`, short-exponent write-up s4_samplers.tex at a7d4e8d8.
Two independent runs, conditioned jointly on success and distinctness, give the
uniform ordered distinct-pair law if successful single runs are uniform. The
uniform instance uses Part I's routine without the excluded prime. The clean
bounds hold for every `v ≥ 4`; the last clause concerns passing parameter tests. -/
def lem_se_uniform_sampler : Prop :=
  (∀ (P : PrimeSampler) (t : ℕ), t ∈ P.lengths →
    0 < 1 - P.dummyBound t ∧
    1 - P.dummyBound t ≤ 1 - (ProbComp.eval (SE.drawModulus P t) none).toReal ∧
    (∀ S : Finset ℕ, SuccessfulPrimesUniform (P.run t) S →
      OrderedDistinctPrimesUniform (P.modulusLaw t) S)) ∧
  (∃ P : PrimeSampler, P.IsUniform ∧ P.CoversFourthPowersFrom 64 ∧ P.NegligibleErrors ∧
    (∀ t ∈ P.lengths,
      SuccessfulPrimesUniform (P.run t) (bitPrimes t) ∧
      OrderedDistinctPrimesUniform (P.modulusLaw t) (bitPrimes t) ∧
      P.modulusLaw t = (LevelledHE.dcrModulusLaw t).map (fun d => some d.val)) ∧
    (∀ v : ℕ, 4 ≤ v →
      let t := v ^ 4
      let vSquare : ℝ := (v : ℝ) ^ 2
      let unitFailure := Real.exp (-2 * (t : ℝ) ^ 2)
      let rangeFailure := (2 : ℝ) ^ (-((t : ℝ) ^ 2))
      P.delta t = Real.exp (-8 * vSquare) ∧
      P.epsilon t ≤ (2 : ℝ) ^ (-12 * vSquare) ∧
      setupError P t = 2 * Real.exp (-8 * vSquare) + uniformPrimeAtomBound t + unitFailure ∧
      P.dummyBound t + Real.exp (-81 * vSquare) ≤ (2 : ℝ) ^ (-10 * vSquare) ∧
      P.dummyBound t ≤ (2 : ℝ) ^ (-vSquare) ∧
      4 * P.delta t + 2 * P.epsilon t ≤ (2 : ℝ) ^ (3 - 11 * vSquare) ∧
      (∀ hops : ℕ,
        P.dummyBound t + (hops : ℝ) * (2 : ℝ) ^ (-vSquare) ≤
          ((hops : ℝ) + 1) * (2 : ℝ) ^ (-vSquare)) ∧
      (∀ J' : ℕ, J' ≤ 2 ^ v →
        2 * Real.exp (-8 * vSquare) + uniformPrimeAtomBound t + unitFailure +
          ((J' : ℝ) + 1) * rangeFailure ≤ (2 : ℝ) ^ (-11 * vSquare))) ∧
    ∀ lam, SE.SetupTests lam →
      let p := SE.params lam
      p.t ∈ P.lengths ∧ 4 ≤ p.v ∧ p.J ≤ 2 ^ p.v)

end LevelledHE.Statements

end
