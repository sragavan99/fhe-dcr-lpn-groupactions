module

public import LevelledHE.Defs.SE.Assumptions
public import LevelledHE.Defs.SE.Params
public import LevelledHE.Defs.SE.Samplers

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability
open scoped ENNReal

/-- `lem:se-samplers`, short-exponent write-up s4_samplers.tex at a7d4e8d8.
The conditional uniformity clauses describe each successful atom by the total success mass
times its uniform mass. The generic coupling applies on every supported request history.
The modulus uses two independent runs and discards collisions. Only (a) and (e)
require the length to lie in the sampler's set. The setup clause gives the capped
law with the unit fallback and the ideal law used by the reductions. -/
def lem_se_samplers : Prop :=
  (∀ (P : SE.PrimeSampler) (t : ℕ), 64 ≤ t → t ∈ P.lengths →
    let capped := ProbComp.eval (SE.drawModulus P t)
    let exact := P.modulusLaw t
    (ProbComp.eval (P.run t) none).toReal ≤ P.delta t ∧
    (capped none).toReal ≤ P.dummyBound t ∧
    0 < 1 - P.dummyBound t ∧ exact none = 0 ∧
    (∀ pq : ℕ × ℕ, some pq ∈ capped.support →
      SE.IsBitPrime t pq.1 ∧ SE.IsBitPrime t pq.2 ∧ pq.1 ≠ pq.2 ∧
      LevelledHE.IsModulus t (pq.1 * pq.2)) ∧
    (∀ pq : ℕ × ℕ, capped (some pq) = (1 - capped none) * exact (some pq))) ∧
  (∀ t N : ℕ, 64 ≤ t → LevelledHE.IsModulus t N →
    let sampler := (SE.SamplerRequest.unit t N).sampler
    sampler.exhaustion ≤ ENNReal.ofReal (Real.exp (-2 * (t : ℝ) ^ 2)) ∧
    (∀ c ∈ (ProbComp.eval (SE.DrawComp.run (SE.drawUnit t N))).support,
      c < N ^ 2 ∧ IsUnit (c : ZMod (N ^ 2))) ∧
    (∀ c : ℕ, ProbComp.eval sampler.run (some c) =
      (1 - sampler.exhaustion) *
        (if c < N ^ 2 ∧ Nat.Coprime c N then ((N ^ 2).totient : ℝ≥0∞)⁻¹ else 0))) ∧
  (∀ t m : ℕ, 64 ≤ t → 2 ≤ m →
    let sampler := (SE.SamplerRequest.range t m).sampler
    sampler.exhaustion < ((2 : ℝ≥0∞) ^ (t ^ 2))⁻¹ ∧
    (∀ a : ℕ, ProbComp.eval sampler.run (some a) =
      (1 - sampler.exhaustion) * SE.uniformRange m a) ∧
    SE.DrawComp.exactEval (SE.drawRange t m) = SE.uniformRange m) ∧
  (∀ (ι β α : Type) (sampler : ι → LevelledHE.CappedSampler β)
      (P : OracleComp (fun _ : ι => Option β) α) (m : ℕ) (ε : ℝ≥0∞),
    LevelledHE.DrawsAtMost sampler ε P m →
      (∃ μ : PMF (α × α), μ.map Prod.fst = ProbComp.eval (LevelledHE.cappedRun sampler P) ∧
        μ.map Prod.snd = LevelledHE.exactRun sampler P ∧
        μ.toOuterMeasure {x | x.1 ≠ x.2} ≤ m * ε) ∧
      CloseTo (ProbComp.eval (LevelledHE.cappedRun sampler P)) (LevelledHE.exactRun sampler P)
        (m * ε)) ∧
  (∀ (P : SE.PrimeSampler) (t : ℕ), 64 ≤ t → t ∈ P.lengths →
    let cappedWithFlag := (ProbComp.eval (SE.drawSetupSample P t)).map
      fun o => o.bind fun (N, seed) => seed.map fun gamma => (N, gamma)
    let ideal := (SE.exactSetupLaw P t).map some
    CloseTo cappedWithFlag ideal (ENNReal.ofReal (SE.setupError P t)) ∧
    CloseTo (ProbComp.eval (SE.drawSetup P t)) ideal (ENNReal.ofReal (SE.setupError P t)))

end LevelledHE.Statements

end
