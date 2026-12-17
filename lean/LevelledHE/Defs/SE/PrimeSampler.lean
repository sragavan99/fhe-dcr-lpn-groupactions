module

public import LevelledHE.Defs.LevelledMachines
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.NthRoot.Defs

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-- Primality and the two inequalities defining exactly `t` bits. -/
def IsBitPrime (t p : ℕ) : Prop :=
  p.Prime ∧ 2 ^ (t - 1) ≤ p ∧ p < 2 ^ t

/-- Property (a) for a sampler program, including lengths outside its bounded set. -/
def PrimeSamplerValidOutputs (run : ℕ → ProbComp (Option ℕ)) : Prop :=
  ∀ t ≥ 3, ∀ p, some p ∈ (ProbComp.eval (run t)).support → IsBitPrime t p

/-- Property (b). One fair-coin machine on unary input realizes the procedure, and
one polynomial bounds its schedule at every length `t ≥ 3`. -/
def PrimeSamplerRunsInTime (run : ℕ → ProbComp (Option ℕ)) (clock : Polynomial ℕ) : Prop :=
  TimedOn encUnary (encOption encNat) run (fun _ : Unit => {t | 3 ≤ t})
    (fun _ t => clock.eval t)

/-- `def:se-prime-sampler`, short-exponent write-up s4_samplers.tex at a7d4e8d8.
One fair-coin procedure serves every bit length. The set of lengths at which
the probability bounds apply is independent data. Every invocation uses fresh
coins, so its atom bounds also apply conditional on the history at invocation.
The bound on single-prime probabilities in (d) costs nothing at the large lengths
where a game is defined. A prime with mass `π` gives a circuit polynomial in `t`
that factors from `N` alone with probability at least `π`. The test of
`rem:se-cycle-range` then has advantage at least `π(1 - 2^(2 - 2t))` in either
game. Its size is polynomial in `t` in short-exponent DDH and includes the
additional `8tJ` table input wires in the key-cycle game (`rem:se-sampler-scope`). -/
structure PrimeSampler where
  run : ℕ → ProbComp (Option ℕ)
  clock : Polynomial ℕ
  lengths : Set ℕ
  delta : ℕ → ℝ
  epsilon : ℕ → ℝ
  lengths_ge : ∀ t ∈ lengths, 3 ≤ t
  validOutputs : PrimeSamplerValidOutputs run
  runsInTime : PrimeSamplerRunsInTime run clock
  failure_le : ∀ t ∈ lengths, (ProbComp.eval (run t) none).toReal ≤ delta t
  atom_le : ∀ t ∈ lengths, ∀ p : ℕ, p.Prime →
    (ProbComp.eval (run t) (some p)).toReal ≤ epsilon t
  bound_lt_one : ∀ t ∈ lengths, 2 * delta t + epsilon t < 1

/-- Failure or a collision prevents the formation of a modulus. -/
def distinctPrimePair (p q : Option ℕ) : Option (ℕ × ℕ) := do
  let p ← p
  let q ← q
  if p = q then none else some (p, q)

/-- Two independent calls to the same procedure. -/
def drawPrimePair (sample : ProbComp (Option ℕ)) : ProbComp (Option (ℕ × ℕ)) := do
  let p ← sample
  let q ← sample
  pure (distinctPrimePair p q)

/-- Draw the ordered prime factors, rejecting exhaustion and collisions. -/
def drawModulus (P : PrimeSampler) (t : ℕ) : ProbComp (Option (ℕ × ℕ)) :=
  drawPrimePair (P.run t)

namespace PrimeSampler

/-- The upper bound for rejection of the two primes on `lengths`. -/
noncomputable def dummyBound (P : PrimeSampler) (t : ℕ) : ℝ :=
  2 * P.delta t + P.epsilon t

/-- The joint draw conditioned on two distinct primes. At a length where success
is impossible the totalized law is concentrated at the failure value. -/
noncomputable def modulusLaw (P : PrimeSampler) (t : ℕ) : PMF (Option (ℕ × ℕ)) :=
  OracleComp.totalConditionedSome (drawModulus P t)

/-- Coverage by the sampler's set of all fourth powers from a threshold. -/
def CoversFourthPowersFrom (P : PrimeSampler) (t₁ : ℕ) : Prop :=
  ∀ v : ℕ, t₁ ≤ v ^ 4 → v ^ 4 ∈ P.lengths

end PrimeSampler

/-- The bit lengths of the uniform routine. -/
def uniformPrimeLengths : Set ℕ := {t | ∃ v : ℕ, 3 ≤ v ∧ t = v ^ 4}

/-- At lengths `v⁴` with `3 ≤ v`, the routine is Part I's prime sampler without
exclusions. The fourth-root test precedes the bounded retries. -/
noncomputable def uniformPrimeRun (t : ℕ) : ProbComp (Option ℕ) :=
  let v := Nat.nthRoot 4 t
  if 3 ≤ v ∧ t = v ^ 4 then
    (LevelledHE.SamplerRequest.prime t v none).sampler.run
  else pure none

/-- The advertised uniform and safe prime failure bound at `t = v⁴`. -/
noncomputable def primeFailureBound (t : ℕ) : ℝ := Real.exp (-8 * Real.sqrt t)

/-- The advertised atom bound for uniform primes. -/
noncomputable def uniformPrimeAtomBound (t : ℕ) : ℝ := t * (2 : ℝ) ^ (2 - (t : ℝ))

/-- Identifies the uniform instance by its procedure, supported lengths and two bounds.
Its choice of certifying polynomial plays no role in this identification. -/
def PrimeSampler.IsUniform (P : PrimeSampler) : Prop :=
  P.run = uniformPrimeRun ∧ P.lengths = uniformPrimeLengths ∧
    P.delta = primeFailureBound ∧ P.epsilon = uniformPrimeAtomBound

end LevelledHE.SE

end
