module

public import CslibFrontier.Languages.Probabilistic.Retry
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Samplers of the scheme

`lem:samplers`, paper-v2 app_primes.tex at f8b6d4a6. `CappedSampler.run` uses bounded retry.
`some` is the first accepted proposal, and `none` records exhaustion. The exact sampler is the law
of an accepted proposal, which is the law of the first success of an unbounded sequence of draws.
When success has probability zero the Lean exact law is concentrated at `none`.

The scheme's requests use fair bits, read least significant bit first.

- The prime sampler proposes a uniform integer in `[2^(t-1),2^t)` and tests primality and
  inequality with the first prime if present. Its cap is `32tv²` for `v = ⌈log₂(λ+2)⌉`.
- The unit sampler proposes `4t` bits, accepts values below `N²` coprime to `N`, and returns
  `1` if all `128t²` proposals fail.
- The field sampler proposes `⌈log₂ r⌉` bits, accepts values below `r`, and returns `0` if all
  `t²` proposals fail.
- The fair-bit request produces an exact draw for a dyadic replacement branch or for selection
  from a power of two of lanes.

The matrix sampler uses the ideal uniform proposal law. The reductions' fair-coin approximation
is described at `app:sampling`. For the scheme, `DrawComp.run` interprets every request with its
capped sampler and `DrawComp.exactEval` uses the exact law. `DrawsAtMost` specifies the hypotheses
of the coupling in `lem:samplers`(f).
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability
open scoped ENNReal

/-! ### Fair bits -/

/-- The number read from bits, least significant first: `Σ_i b_i 2^i` (Batteries' `Nat.ofBits`). -/
def natOfBits (bs : List Bool) : ℕ := Nat.ofBits bs.get

/-- `k` fair bits, read as a number in `[0, 2^k)` (least significant bit first). -/
noncomputable def fairNumber (k : ℕ) : ProbComp ℕ := natOfBits <$> BitString.sampleList k

/-! ### Capped samplers and their exact samplers -/

/-- **A capped sampler** ("Samplers"): one draw `attempt` (a probabilistic program, `ProbComp`:
its primitive draws are uniform on finite ranges; the scheme's samplers `SamplerRequest.sampler` use
fair bits only, `invertibleSampler` the ideal uniform law on matrices), the test `good` of success,
and the cap: the sampler repeats the draw until it succeeds, at most `cap` times. -/
structure CappedSampler (β : Type) where
  /-- One draw. -/
  attempt : ProbComp β
  /-- Success of a draw. -/
  good : β → Prop
  /-- Success is decidable (classically for the scheme's samplers). -/
  decGood : DecidablePred good
  /-- The cap: the maximal number of draws. -/
  cap : ℕ

namespace CappedSampler

variable {β : Type} (s : CappedSampler β)

/-- **The capped program**: at most `cap` independent draws, returning `some` of the first
successful one, and `none` if all fail (the sampler is *exhausted*). -/
noncomputable def run : ProbComp (Option β) :=
  letI := s.decGood
  OracleComp.retry s.good s.attempt s.cap

/-- The probability that the capped sampler is exhausted. -/
noncomputable def exhaustion : ℝ≥0∞ := ProbComp.eval s.run none

/-- The probability that one draw succeeds. -/
noncomputable def successProb : ℝ≥0∞ := (ProbComp.eval s.attempt).toOuterMeasure {b | s.good b}

/-- One draw, returning `some` of it when it succeeds and `none` otherwise. -/
noncomputable def attemptOption : ProbComp (Option β) :=
  letI := s.decGood
  (fun b => if s.good b then some b else none) <$> s.attempt

/-- **The exact sampler**: the law of `some` of the first successful draw of an unbounded sequence
of draws, that is, the law of one draw conditioned on success (cslib-frontier's
`totalConditionedSome`); the point mass at `none` if no draw can succeed. -/
noncomputable def exact : PMF (Option β) :=
  OracleComp.totalConditionedSome s.attemptOption

end CappedSampler

/-! ### Programs with capped draws, and the hypothesis of `lem:samplers`(f) -/

/-- **The run of a program with capped draws**: every request `q` is answered by the capped
sampler `sampler q` (with fresh coins). -/
noncomputable def cappedRun {ι β α : Type} (sampler : ι → CappedSampler β)
    (P : OracleComp (fun _ : ι => Option β) α) : ProbComp α :=
  OracleComp.interpret (fun q => (sampler q).run) P

/-- **The run of a program with exact draws**: every request `q` is answered by the exact sampler
of `sampler q`. -/
noncomputable def exactRun {ι β α : Type} (sampler : ι → CappedSampler β)
    (P : OracleComp (fun _ : ι => Option β) α) : PMF α :=
  OracleComp.evalWith (fun q => (sampler q).exact) P

/-- **At most `m` capped draws, each exhausted with probability at most `ε`** (`lem:samplers`(f)):
along every run of `P` in which each draw returns a value that its capped sampler can return, `P`
makes at most `m` draws, and the sampler of each draw is exhausted with probability at most `ε`.
A draw's probability of exhaustion depends only on its request, since its coins are fresh; so this
is "each exhausted with probability at most `ε` conditional on everything computed before it". -/
inductive DrawsAtMost {ι β α : Type} (sampler : ι → CappedSampler β) (ε : ℝ≥0∞) :
    OracleComp (fun _ : ι => Option β) α → ℕ → Prop
  /-- A program that returns a value makes no draw. -/
  | pure (a : α) (m : ℕ) : DrawsAtMost sampler ε (pure a) m
  /-- A draw, followed along each of its possible answers by at most `m` further draws. -/
  | queryBind (q : ι) (cont : Option β → OracleComp (fun _ : ι => Option β) α) (m : ℕ)
      (hq : (sampler q).exhaustion ≤ ε)
      (hcont : ∀ o ∈ (ProbComp.eval (sampler q).run).support, DrawsAtMost sampler ε (cont o) m) :
      DrawsAtMost sampler ε (OracleComp.query (spec := fun _ : ι => Option β) q >>= cont) (m + 1)

/-! ### The scheme's samplers -/

/-- **A request to one of the scheme's samplers** (`lem:samplers`). -/
inductive SamplerRequest where
  /-- The prime sampler (a) for `t`-bit primes, with cap `32 t v²` (`v = ⌈log(λ+2)⌉`), rejecting
  also `avoid` (the first prime of the modulus) when it is given. -/
  | prime (t v : ℕ) (avoid : Option ℕ)
  /-- The unit sampler (b) for the modulus `N`, at prime length `t`. -/
  | unit (t N : ℕ)
  /-- The field sampler (c) for the prime `r`, at prime length `t`. -/
  | field (t r : ℕ)
  /-- `k` fair bits read as a number (d): an exact draw, never exhausted. -/
  | bits (k : ℕ)

/-- One draw of the prime sampler: an integer uniform in `[2^(t-1), 2^t)`, drawn from `t - 1` fair
bits as `2^(t-1)` plus the number they represent. -/
noncomputable def primeAttempt (t : ℕ) : ProbComp ℕ := (2 ^ (t - 1) + ·) <$> fairNumber (t - 1)

/-- **The scheme's capped samplers** (`lem:samplers`(a)–(d)):
- `prime t v avoid`: draws of `primeAttempt t`, success if prime and different from `avoid`, at most
  `32 t v²` draws;
- `unit t N`: `4t` fair bits, success if below `N²` and coprime to `N`, at most `128 t²` draws;
- `field t r`: `⌈log r⌉` fair bits, success if below `r`, at most `t²` draws;
- `bits k`: `k` fair bits, always successful, one draw. -/
noncomputable def SamplerRequest.sampler : SamplerRequest → CappedSampler ℕ
  | .prime t v avoid =>
      { attempt := primeAttempt t
        good := fun p => p.Prime ∧ some p ≠ avoid
        decGood := Classical.decPred _
        cap := 32 * t * v ^ 2 }
  | .unit t N =>
      { attempt := fairNumber (4 * t)
        good := fun c => c < N ^ 2 ∧ Nat.Coprime c N
        decGood := Classical.decPred _
        cap := 128 * t ^ 2 }
  | .field t r =>
      { attempt := fairNumber (Nat.clog 2 r)
        good := fun a => a < r
        decGood := Classical.decPred _
        cap := t ^ 2 }
  | .bits k =>
      { attempt := fairNumber k
        good := fun _ => True
        decGood := Classical.decPred _
        cap := 1 }

/-- **A program of the scheme**: an oracle program whose only randomness is a request to one of the
scheme's samplers, answered by `some` value or by `none` when the sampler is exhausted. -/
abbrev DrawComp (α : Type) : Type := OracleComp (fun _ : SamplerRequest => Option ℕ) α

namespace DrawComp

/-- **The scheme's program as run**: every request answered by the capped sampler, with fresh
coins. -/
noncomputable def run {α : Type} (P : DrawComp α) : ProbComp α :=
  cappedRun SamplerRequest.sampler P

/-- **The scheme's program with exact draws**: every request answered by the exact sampler. -/
noncomputable def exactEval {α : Type} (P : DrawComp α) : PMF α :=
  exactRun SamplerRequest.sampler P

end DrawComp

/-! ### The draws of the scheme, with the paper's fallbacks -/

/-- A draw of the prime sampler (a): `some` prime, or `none` if exhausted. -/
def drawPrime (t v : ℕ) (avoid : Option ℕ) : DrawComp (Option ℕ) :=
  OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) (.prime t v avoid)

/-- **The two primes of a modulus** (a): the prime sampler, then the prime sampler rejecting also
the first prime; `none` if one of them is exhausted. -/
def drawModulus (t v : ℕ) : DrawComp (Option (ℕ × ℕ)) := do
  match ← drawPrime t v none with
  | none => pure none
  | some p =>
    match ← drawPrime t v (some p) with
    | none => pure none
    | some q => pure (some (p, q))

/-- A draw of the unit sampler (b) for the modulus `N`: the first successful draw, or `1` if the
sampler is exhausted. -/
def drawUnit (t N : ℕ) : DrawComp ℕ := do
  let o ← OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) (.unit t N)
  pure (o.getD 1)

/-- A draw of the field sampler (c) for the prime `r`: the first successful draw, or `0` if the
sampler is exhausted. -/
def drawField (t r : ℕ) : DrawComp ℕ := do
  let o ← OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) (.field t r)
  pure (o.getD 0)

/-- `k` fair bits read as a number (d). -/
def drawBits (k : ℕ) : DrawComp ℕ := do
  let o ← OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) (.bits k)
  pure (o.getD 0)

/-- **One coordinate of the replacement noise with `τ = 2^{-k}`** (`def:replacement-noise`;
`lem:samplers`(c), (d)): the branch is drawn exactly from `k` fair bits (replaced, with probability
`2^{-k}`, when all of them are `0`; the bits request is never exhausted), and the replaced value is a
draw of the field sampler. With exact draws (`DrawComp.exactEval`) the coordinate has law `𝒟_τ`
exactly (`lem:samplers`(d)); with the capped samplers (`DrawComp.run`) the field draw may be
exhausted (probability below `2^{-t²}`, fallback `0`), so the coordinate has law `𝒟_τ` only up to
that exhaustion (gate 1b external audit, group 2, finding 1). -/
def drawNoise (t r k : ℕ) : DrawComp ℕ := do
  let branch ← drawBits k
  if branch = 0 then drawField t r else pure 0

/-! ### Invertible matrices (`lem:samplers`(e)) -/

/-- **The sampler of invertible matrices** (`lem:samplers`(e)): uniform matrices in `𝔽_r^{𝖽×𝖽}`
(`𝖽 = dim`) until one is invertible, at most `𝔯 = tries` times. The draw is the ideal proposal law
(`ProbComp.uniform` on matrices), not a program from fair bits; the fair-coin implementation is the
approximation of "Sampling in reductions" (gate 1b external audit, group 2, finding 2). -/
noncomputable def invertibleSampler (r dim tries : ℕ) [NeZero r] :
    CappedSampler (Matrix (Fin dim) (Fin dim) (ZMod r)) where
  attempt := ProbComp.uniform (Matrix (Fin dim) (Fin dim) (ZMod r))
  good := fun M => IsUnit M.det
  decGood := Classical.decPred _
  cap := tries

end LevelledHE

end
