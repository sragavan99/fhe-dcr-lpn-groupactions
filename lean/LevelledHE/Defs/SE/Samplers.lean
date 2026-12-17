module

public import LevelledHE.Defs.SE.PrimeSampler

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Probability

/-- `def:se-samplers`, short-exponent write-up s4_samplers.tex at a7d4e8d8.
The prime sampler runs as a separate procedure. The other requests retain Part I's
implementations, with range sampling available for every positive upper bound. -/
inductive SamplerRequest where
  | unit (t N : ℕ)
  | range (t m : ℕ)
  | bits (k : ℕ)

/-- The proposal, acceptance test and cap are inherited from Part I. Its field sampler's
proposal and test are already defined on an arbitrary upper bound. -/
noncomputable def SamplerRequest.sampler : SamplerRequest → CappedSampler ℕ
  | .unit t N => (LevelledHE.SamplerRequest.unit t N).sampler
  | .range t m => (LevelledHE.SamplerRequest.field t m).sampler
  | .bits k => (LevelledHE.SamplerRequest.bits k).sampler

/-- A program drawing from the short-exponent sampler requests. -/
abbrev DrawComp (α : Type) : Type := OracleComp (fun _ : SamplerRequest => Option ℕ) α

namespace DrawComp

/-- Run each request with its bounded retry sampler. -/
noncomputable def run {α : Type} (P : DrawComp α) : ProbComp α :=
  cappedRun SamplerRequest.sampler P

/-- Run each request with its law conditional on an accepted proposal. -/
noncomputable def exactEval {α : Type} (P : DrawComp α) : PMF α :=
  exactRun SamplerRequest.sampler P

end DrawComp

/-- Translate Part I's unit, field and bit requests into the shared SE requests.
The excluded-prime request is outside this translation and receives failure. -/
def SamplerRequest.ofPartI : LevelledHE.SamplerRequest → Option SamplerRequest
  | .prime _ _ _ => none
  | .unit t N => some (.unit t N)
  | .field t m => some (.range t m)
  | .bits k => some (.bits k)

/-- Reuse a Part I draw through the corresponding requests. -/
def DrawComp.ofPartI {α : Type} (P : LevelledHE.DrawComp α) : DrawComp α :=
  OracleComp.substitute (fun q =>
    match SamplerRequest.ofPartI q with
    | none => pure none
    | some request => OracleComp.query request) P

/-- Draw a unit modulo `N²`, with fallback `1`. -/
def drawUnit (t N : ℕ) : DrawComp ℕ :=
  DrawComp.ofPartI (LevelledHE.drawUnit t N)

/-- Draw from `[0,m)`, with fallback `0`. The singleton draw is a constant; the same
constant totalizes the empty range. -/
def drawRange (t m : ℕ) : DrawComp ℕ :=
  if m ≤ 1 then pure 0 else DrawComp.ofPartI (LevelledHE.drawField t m)

/-- Read `k` fair bits as a number, least significant first.
Used with `k = ell` for an exponent and `k = e` for a selection among `2^e` lanes. -/
def drawBits (k : ℕ) : DrawComp ℕ :=
  DrawComp.ofPartI (LevelledHE.drawBits k)

/-- Given the outcome of the two prime draws, draw the seed and retain unit exhaustion. -/
def drawSetupSampleAt (t : ℕ) (factors : Option (ℕ × ℕ)) :
    DrawComp (Option (ℕ × Option ℕ)) := do
  match factors with
  | none => pure none
  | some (p, q) =>
    let N := p * q
    let seed ← OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) (.unit t N)
    pure (some (N, seed))

/-- The two prime runs and the capped draw for the base seed, with their failure values. -/
noncomputable def drawSetupSample (P : PrimeSampler) (t : ℕ) :
    ProbComp (Option (ℕ × Option ℕ)) := do
  let factors ← drawModulus P t
  (drawSetupSampleAt t factors).run

/-- The setup draws used by KeyGen. Missing or colliding primes give the dummy case.
An exhausted unit draw uses the seed `1`. -/
noncomputable def drawSetup (P : PrimeSampler) (t : ℕ) : ProbComp (Option (ℕ × ℕ)) :=
  (Option.map fun (N, seed) => (N, seed.getD 1)) <$> drawSetupSample P t

end LevelledHE.SE

end
