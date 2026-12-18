module

public import LevelledHE.Defs.SE.Samplers
public import LevelledHE.Defs.SE.SamplerInstances
public import LevelledHE.Sanity.SE.PrimeSampler
public import LevelledHE.Sanity.Samplers

@[expose] public section

namespace LevelledHE.SE.Sanity

open Cslib
open scoped ENNReal

example :
    (LevelledHE.SamplerRequest.prime 20 3 none).sampler.cap = 32 * 20 * 3 ^ 2 ∧
    (SamplerRequest.unit 20 35).sampler.cap = 128 * 20 ^ 2 ∧
    (SamplerRequest.range 20 1225).sampler.cap = 400 ∧
    (SamplerRequest.bits 6).sampler.cap = 1 := ⟨rfl, rfl, rfl, rfl⟩

/-- A candidate well beyond N can be accepted as a unit or as a long exponent. -/
example :
    (SamplerRequest.unit 20 35).sampler.good 36 ∧
    ¬ (SamplerRequest.unit 20 35).sampler.good 35 ∧
    (SamplerRequest.range 20 1225).sampler.good 1224 ∧
    ¬ (SamplerRequest.range 20 1225).sampler.good 1225 :=
  ⟨⟨by decide, by decide⟩, fun h => (by decide : ¬ Nat.Coprime 35 35) h.2,
    (show 1224 < 1225 by decide), (show ¬ 1225 < 1225 by decide)⟩

example :
    (LevelledHE.SamplerRequest.prime 3 2 none).sampler.good 5 ∧
    (LevelledHE.SamplerRequest.prime 3 2 none).sampler.good 7 :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- At unsupported lengths neither concrete routine starts a retry loop. -/
example : uniformPrimeRun 3 = pure none ∧ safePrimeRun (Polynomial.C 1) 3 = pure none := by
  refine ⟨?_, ?_⟩
  · norm_num [uniformPrimeRun, show Nat.nthRoot 4 3 = 1 by decide]
  · simp [safePrimeRun, show ¬ 64 ≤ (3 : ℕ) by decide]

/-- At a supported uniform length the cap uses the fourth root. -/
example : uniformPrimeRun 81 =
    (LevelledHE.SamplerRequest.prime 81 3 none).sampler.run := by
  norm_num [uniformPrimeRun, show Nat.nthRoot 4 81 = 3 by decide]

/-- A fourth power below the uniform routine's range still returns failure. -/
example : uniformPrimeRun 16 = pure none := by
  norm_num [uniformPrimeRun, show Nat.nthRoot 4 16 = 2 by decide]

/-- At 81 the procedure uses the safe-prime test and the cap `8 · 2 · 3²`.
The non-fourth power 80 fails immediately despite meeting the lower bound. -/
example : safePrimeRun (Polynomial.C 2) 81 =
      (⟨LevelledHE.primeAttempt 81, IsSafePrime, Classical.decPred _, 144⟩ :
        LevelledHE.CappedSampler ℕ).run ∧
    safePrimeRun (Polynomial.C 2) 80 = pure none := by
  constructor
  · norm_num [safePrimeRun, show Nat.nthRoot 4 81 = 3 by decide]
  · norm_num [safePrimeRun, show Nat.nthRoot 4 80 = 2 by decide]

example : IsSafePrime 7 ∧ ¬ IsSafePrime 3 := by
  unfold IsSafePrime
  decide

/-- A matching unit query distinguishes success from the fallback, and the
range result is specific to the interval. -/
def toySamplerAnswer (hasUnit : Bool) : SamplerRequest → Id (Option ℕ)
  | .unit 3 35 => if hasUnit then some 2 else none
  | .range 20 1225 => some 1224
  | .bits 6 => some 17
  | _ => none

example :
    OracleComp.interpret (m := Id) (toySamplerAnswer true) (drawUnit 3 35) = 2 ∧
    OracleComp.interpret (m := Id) (toySamplerAnswer false) (drawUnit 3 35) = 1 ∧
    OracleComp.interpret (m := Id) (toySamplerAnswer true) (drawBits 6) = 17 := ⟨rfl, rfl, rfl⟩

example :
    OracleComp.interpret (m := Id) (toySamplerAnswer true) (drawRange 20 1225) = 1224 ∧
    OracleComp.interpret (m := Id) (fun _ => none) (drawRange 20 1225) = 0 ∧
    OracleComp.interpret (m := Id) (fun _ => some 99) (drawRange 20 1) = 0 := ⟨rfl, rfl, rfl⟩

example :
    OracleComp.interpret (m := Id) (toySamplerAnswer true) (drawSetupSampleAt 3 (some (5, 7))) =
      some (35, some 2) ∧
    OracleComp.interpret (m := Id) (toySamplerAnswer false) (drawSetupSampleAt 3 (some (5, 7))) =
      some (35, none) ∧
    OracleComp.interpret (m := Id) (toySamplerAnswer false) (drawSetupSampleAt 3 none) = none :=
  ⟨rfl, rfl, rfl⟩

example (P : PrimeSampler) (h : drawSetupSample P 3 = pure (some (35, none))) :
    drawSetup P 3 = pure (some (35, 1)) := by
  simp [drawSetup, h]

example : drawSetup toyCollidingSampler 3 = pure none := by
  simp [drawSetup, drawSetupSample, drawModulus, drawPrimePair, toyCollidingSampler,
    toyCertainPrimeRun, distinctPrimePair, drawSetupSampleAt, DrawComp.run, cappedRun]

/-- The singleton uses no coins under either interpretation. -/
example :
    DrawComp.run (drawRange 20 1) = pure 0 ∧
    DrawComp.exactEval (drawRange 20 1) = PMF.pure 0 := ⟨rfl, rfl⟩

/-- One guaranteed-success bit request with zero bits returns `some 0`. -/
example : DrawComp.run (OracleComp.query (.bits 0) : DrawComp (Option ℕ)) = pure (some 0) := by
  simp [DrawComp.run, cappedRun, SamplerRequest.sampler, LevelledHE.SamplerRequest.sampler,
    CappedSampler.run, OracleComp.retry_succ, fairNumber, BitString.sampleList, natOfBits]

/-- At cap zero the range request exhausts, while its exact interpretation still samples. -/
example : DrawComp.run (OracleComp.query (.range 0 2) : DrawComp (Option ℕ)) = pure none := by
  simp [DrawComp.run, cappedRun, SamplerRequest.sampler, LevelledHE.SamplerRequest.sampler,
    CappedSampler.run]

example :
    DrawComp.exactEval (OracleComp.query (.range 0 2) : DrawComp (Option ℕ)) (some 1) =
      (2 : ℝ≥0∞)⁻¹ := by
  rw [DrawComp.exactEval, exactRun, OracleComp.evalWith_query]
  change (LevelledHE.SamplerRequest.field 0 2).sampler.exact (some 1) = _
  simpa using LevelledHE.Sanity.Samplers.exact_field 0 2 (by decide) 1

end LevelledHE.SE.Sanity

end
