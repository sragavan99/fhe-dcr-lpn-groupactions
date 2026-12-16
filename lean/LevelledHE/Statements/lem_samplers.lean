module

public import LevelledHE.Defs.Levelled
public import LevelledHE.Defs.Assumptions
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Probability
open scoped ENNReal

/-- `lem:samplers`, paper-v2 app_primes.tex at f8b6d4a6. For `t ≥ 64`, the scheme's
samplers satisfy the following.

- (a) The prime sampler has cap `32tv²` for `v = ⌈log(λ+2)⌉`, success probability at least
  `1/(4t)` per proposal and exhaustion probability at most `exp(-8v²)`. The primality predicate
  determines the exact acceptance test. When sampling a modulus, the second sampler also rejects
  the first prime. Conditioned on neither sampler exhausting, the ordered pair has law
  `dcrModulusLaw t`.
- (b) The unit sampler has cap `128t²`, each proposal succeeds with probability at least
  `1/64`, and exhaustion has probability at most `exp(-2t²)`. The output is uniform conditional
  on success, and the fallback is the unit `1`.
- (c) For prime `r < 2^t`, the field sampler has cap `t²`, success probability above `1/2` per
  proposal, exhaustion probability below `2^{-t²}` and fallback `0`. Its conditional successful
  output is uniform. Every `r ∈ ℛ` satisfies the field bound at `t ≥ 64`.
- (d) Test (6) gives a dyadic replacement rate at most `1/16`, with the replacement branch
  drawn exactly from `log(1/τ_r)` bits. The input, internal and delivered lane counts are powers of
  two and `selectIndex` gives the corresponding exact law.
- (e) Over an odd prime field a uniform square matrix of positive dimension is invertible with
  probability above `1/2`, so the exhaustion probability for cap `tries ≥ 1` is below
  `2^{-tries}`. This uses the ideal uniform proposal law.
- (f) `DrawsAtMost sampler ε P m` bounds the number of requests on supported runs and the
  exhaustion risk given each request history. There is a coupling of capped and exact runs that
  disagree with probability at most `mε`, which also bounds statistical distance.

The KeyGen consequence bounds the dummy-key probability by `2(L+1)(Γ+1)exp(-8v²)`.
The exact laws for distinct primes, units and field elements are explicit for use in
`lem:one-lane`, `lem:chain` and `thm:levelled-secure`. A capped request proposal uses the
sampler of `Defs/Samplers.lean`. Exact requests use its conditional accepted law. For (e), the
finite uniform matrix proposal is approximated from fair bits as in `app:sampling`. -/
def lem_samplers : Prop :=
  -- (a) Paillier primes
  (∀ t v : ℕ, 64 ≤ t →
    (∀ x : ℕ, ProbComp.eval (primeAttempt t) x =
      if 2 ^ (t - 1) ≤ x ∧ x < 2 ^ t then ((2 : ℝ≥0∞) ^ (t - 1))⁻¹ else 0) ∧
    (∀ avoid : Option ℕ,
      1 / (4 * (t : ℝ≥0∞)) ≤ (SamplerRequest.prime t v avoid).sampler.successProb) ∧
    (∀ avoid : Option ℕ, (SamplerRequest.prime t v avoid).sampler.exhaustion ≤
      ENNReal.ofReal (Real.exp (-8 * (v : ℝ) ^ 2))) ∧
    (∀ pq : ℕ × ℕ, ProbComp.eval (DrawComp.run (drawModulus t v)) (some pq) =
      (1 - ProbComp.eval (DrawComp.run (drawModulus t v)) none) *
        ((dcrModulusLaw t).map Subtype.val) pq)) ∧
  -- (b) units
  (∀ t N : ℕ, 64 ≤ t → IsModulus t N →
    1 / 64 ≤ (SamplerRequest.unit t N).sampler.successProb ∧
    (SamplerRequest.unit t N).sampler.exhaustion ≤ ENNReal.ofReal (Real.exp (-2 * (t : ℝ) ^ 2)) ∧
    (∀ c ∈ (ProbComp.eval (DrawComp.run (drawUnit t N))).support,
      c < N ^ 2 ∧ IsUnit (c : ZMod (N ^ 2))) ∧
    (∀ c : ℕ, ProbComp.eval (SamplerRequest.unit t N).sampler.run (some c) =
      (1 - (SamplerRequest.unit t N).sampler.exhaustion) *
        (if c < N ^ 2 ∧ Nat.Coprime c N then ((N ^ 2).totient : ℝ≥0∞)⁻¹ else 0))) ∧
  -- (c) field elements and lift coins
  (∀ t r : ℕ, 64 ≤ t → r.Prime → r < 2 ^ t →
    1 / 2 < (SamplerRequest.field t r).sampler.successProb ∧
    (SamplerRequest.field t r).sampler.exhaustion < ((2 : ℝ≥0∞) ^ (t ^ 2))⁻¹ ∧
    (∀ a : ℕ, ProbComp.eval (SamplerRequest.field t r).sampler.run (some a) =
      (1 - (SamplerRequest.field t r).sampler.exhaustion) *
        (if a < r then (r : ℝ≥0∞)⁻¹ else 0))) ∧
  -- (c) every `r ∈ ℛ` is less than `2^t` (`252fd8d2`)
  (∀ (α θ δ' : ℚ) (lam : ℕ), 64 ≤ (params α θ δ' lam).t →
    ∀ r ∈ (params α θ δ' lam).Rlist, r < 2 ^ (params α θ δ' lam).t) ∧
  -- (d) exact draws
  (∀ (α θ δ' : ℚ) (lam : ℕ), 64 ≤ (params α θ δ' lam).t →
    (∀ (r : ℕ) [NeZero r], r ∈ (params α θ δ' lam).Rlist → (params α θ δ' lam).tau r < 1 / 8 →
      4 ≤ tauExp (params α θ δ' lam) r ∧
      (params α θ δ' lam).tau r = (2 : ℝ) ^ (-(tauExp (params α θ δ' lam) r : ℤ)) ∧
      ProbComp.eval (DrawComp.run (drawBits (tauExp (params α θ δ' lam) r))) 0 =
        ENNReal.ofReal ((params α θ δ' lam).tau r) ∧
      DrawComp.exactEval (drawNoise (params α θ δ' lam).t r (tauExp (params α θ δ' lam) r)) =
        (replacementNoise r ((params α θ δ' lam).tau r)).map ZMod.val) ∧
    (∀ L : ℕ, (∃ k, nuL lam L = 2 ^ k) ∧ ∃ k, (params α θ δ' lam).nu = 2 ^ k)) ∧
  (∀ k i : ℕ, ProbComp.eval (DrawComp.run (selectIndex (2 ^ k))) i =
    if i < 2 ^ k then ((2 : ℝ≥0∞) ^ k)⁻¹ else 0) ∧
  -- (e) invertible matrices
  (∀ (r : ℕ) [NeZero r], r.Prime → r ≠ 2 → ∀ dim tries : ℕ, 1 ≤ dim →
    1 / 2 < (invertibleSampler r dim tries).successProb ∧
    (1 ≤ tries → (invertibleSampler r dim tries).exhaustion < ((2 : ℝ≥0∞) ^ tries)⁻¹)) ∧
  -- (f) coupling of capped and exact draws
  (∀ (ι β α : Type) (sampler : ι → CappedSampler β) (P : OracleComp (fun _ : ι => Option β) α)
      (m : ℕ) (ε : ℝ≥0∞), DrawsAtMost sampler ε P m →
    (∃ μ : PMF (α × α), μ.map Prod.fst = ProbComp.eval (cappedRun sampler P) ∧
      μ.map Prod.snd = exactRun sampler P ∧ μ.toOuterMeasure {x | x.1 ≠ x.2} ≤ m * ε) ∧
    CloseTo (ProbComp.eval (cappedRun sampler P)) (exactRun sampler P) (m * ε)) ∧
  -- consequence for KeyGen
  (∀ (S : LevelledSetup) (lam L : ℕ), 64 ≤ (S.prm lam).t →
    Pr[ProbComp.eval (DrawComp.run (S.keyGen lam L)), {k | k.IsDummy}] ≤
      2 * (L + 1) * ((S.prm lam).Gamma + 1) * Real.exp (-8 * (logLam lam : ℝ) ^ 2)) ∧
  -- exact samplers: (a) the modulus with exact draws
  (∀ t v : ℕ, 64 ≤ t →
    DrawComp.exactEval (drawModulus t v) = (dcrModulusLaw t).map fun d => some d.val) ∧
  -- exact samplers: (b) units
  (∀ t N : ℕ, IsModulus t N →
    (SamplerRequest.unit t N).sampler.exact none = 0 ∧
    ∀ c : ℕ, (SamplerRequest.unit t N).sampler.exact (some c) =
      if c < N ^ 2 ∧ Nat.Coprime c N then ((N ^ 2).totient : ℝ≥0∞)⁻¹ else 0) ∧
  -- exact samplers: (c) field elements
  (∀ t r : ℕ, r.Prime →
    (SamplerRequest.field t r).sampler.exact none = 0 ∧
    ∀ a : ℕ, (SamplerRequest.field t r).sampler.exact (some a) =
      if a < r then (r : ℝ≥0∞)⁻¹ else 0)

end LevelledHE.Statements

end
