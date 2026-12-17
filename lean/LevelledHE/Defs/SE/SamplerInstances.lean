module

public import LevelledHE.Defs.SE.PrimeSampler

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Probability
open scoped ENNReal

/-- The primes in the leading-one proposal interval. -/
noncomputable def bitPrimes (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2 ^ (t - 1)) (2 ^ t)).filter Nat.Prime

/-- A prime whose half-predecessor is also prime. -/
def IsSafePrime (p : ℕ) : Prop := p.Prime ∧ ((p - 1) / 2).Prime

/-- The safe primes in the same proposal interval. -/
noncomputable def bitSafePrimes (t : ℕ) : Finset ℕ := by
  classical
  exact (bitPrimes t).filter IsSafePrime

/-- At fourth-power lengths `t ≥ 64` the safe-prime procedure uses Part I's
leading-one proposal with a safe-prime acceptance predicate. The procedure
depends only on the input length and the polynomial `G`. -/
noncomputable def safePrimeRun (G : Polynomial ℕ) (t : ℕ) : ProbComp (Option ℕ) := by
  classical
  exact
    let v := Nat.nthRoot 4 t
    if 64 ≤ t ∧ t = v ^ 4 then
      (⟨LevelledHE.primeAttempt t, IsSafePrime, Classical.decPred _, 8 * G.eval t * v ^ 2⟩ :
        LevelledHE.CappedSampler ℕ).run
    else pure none

/-- Of an independent, uniform length-`t` proposal, the mass on safe primes. -/
noncomputable def safePrimeProposalMass (t : ℕ) : ℝ :=
  ((ProbComp.eval (LevelledHE.primeAttempt t)).toOuterMeasure {p | IsSafePrime p}).toReal

/-- The atom bound for the safe-prime sampler on its bounded set. -/
noncomputable def safePrimeAtomBound (G : Polynomial ℕ) (t : ℕ) : ℝ :=
  G.eval t * (2 : ℝ) ^ (1 - (t : ℝ))

/-- A successful single run has the uniform law on `S`. -/
def SuccessfulPrimesUniform (program : ProbComp (Option ℕ)) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ ProbComp.eval program none < 1 ∧
    ∀ z : ℕ, ProbComp.eval program (some z) =
      (1 - ProbComp.eval program none) *
        (if z ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0)

/-- The uniform law on ordered, distinct pairs drawn from `S`. The law has no
mass at the failure value. -/
def OrderedDistinctPrimesUniform (law : PMF (Option (ℕ × ℕ))) (S : Finset ℕ) : Prop :=
  let distinct := (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)
  law none = 0 ∧ ∀ pq : ℕ × ℕ, law (some pq) =
    if pq ∈ distinct then (distinct.card : ℝ≥0∞)⁻¹ else 0

end LevelledHE.SE

end
