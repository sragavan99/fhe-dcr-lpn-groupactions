module

public import LevelledHE.Defs.SE.Cycle
public import LevelledHE.Defs.SE.SamplerInstances

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE LevelledHE.SE Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability
open scoped NNReal

open Classical in
/-- `rem:se-sampler-scope`, short-exponent write-up s4_samplers.tex at a7d4e8d8.
Missing arbitrarily large canonical DDH lengths rules out `asm:se-ddh`. In either game,
where it is defined, a circuit that factors from `N` alone with probability `π` yields
advantage at least `π(1 − 2^(2 − 2t))`. The reduction uses a quotient, a factor check
and a test on the last residue. The circuit sizes charge every input wire, including
the cycle table. The DDH consequence uses canonical prime lengths under L73.

A sampler supported on smooth prime predecessors rules out both assumptions when it
covers all sufficiently large fourth powers. The atom-mass estimate explains property
(d) on the lengths used by the games. The safe-prime instance meets the coverage
condition under the density hypothesis of `lem:se-safe-sampler`. -/
def rem_se_sampler_scope : Prop :=
  let ddhDefined (P : PrimeSampler) (ell : ℕ) := 1 ≤ ell ∧ seT ell ∈ P.lengths
  let cycleT (lam : ℕ) := (SE.params lam).t
  let factorBudget {tOf : ℕ → ℕ} (F : (n : ℕ) → ModulusFactoringCircuit (tOf n)) :=
    ∃ B : Polynomial ℕ, ∀ n, 4 * tOf n + (F n).size ≤ B.eval (tOf n)
  let advantageFactor (t : ℕ) : ℝ := 1 - (2 : ℝ) ^ (2 - 2 * (t : ℝ))
  let atomMass (P : PrimeSampler) (t z : ℕ) : ℝ :=
    (ProbComp.eval (P.run t) (some z)).toReal
  (∀ P : PrimeSampler, (∀ cutoff, ∃ ell ≥ cutoff, 1 ≤ ell ∧ seT ell ∉ P.lengths) →
    ∀ eps : ℝ, ¬ SEDDHAssumption P seT eps) ∧
  (∃ overhead : Polynomial ℕ,
    (∀ (P : PrimeSampler) (ell : ℕ), ddhDefined P ell →
      let t := seT ell
      let real := seddhReal P seT ell
      let random := seddhRandom P seT ell
      ∀ F : ModulusFactoringCircuit t,
        ∃ A : Circuit Boolean.signature (20 * t) 1,
          A.size ≤ F.size + overhead.eval t ∧
          (∀ word ∈ real.support ∪ random.support,
            cycleCircuitTest A word = pure (factoringChallengeTest t F word)) ∧
          (factoringCircuitSuccess P t F : ℝ) * advantageFactor t ≤
            (wordAdvantage real random (cycleCircuitTest A) : ℝ)) ∧
    (∀ (P : PrimeSampler) (lam : ℕ), KeyCycleDefined P lam →
      let p := SE.params lam
      let real := keyCycleGame P lam false
      let random := keyCycleGame P lam true
      ∀ F : ModulusFactoringCircuit p.t,
        ∃ A : Circuit Boolean.signature (keyCycleViewWidth p.t p.J) 1,
          A.size ≤ F.size + overhead.eval p.t ∧
          (∀ word ∈ real.support ∪ random.support,
            cycleCircuitTest A word = pure (factoringChallengeTest p.t F word)) ∧
          (factoringCircuitSuccess P p.t F : ℝ) * advantageFactor p.t ≤
            (keyCycleAdvantage P lam (cycleCircuitTest A) : ℝ))) ∧
  (∀ (P : PrimeSampler) (F : (ell : ℕ) → ModulusFactoringCircuit (seT ell)),
    factorBudget F →
    (∃ c : ℕ, ∀ cutoff, ∃ ell ≥ cutoff, ddhDefined P ell ∧
      1 / (ell : ℝ) ^ c ≤ (factoringCircuitSuccess P (seT ell) (F ell) : ℝ)) →
    ∀ eps : ℝ, 0 < eps → eps < 1 → ¬ SEDDHAssumption P seT eps) ∧
  (∀ (P : PrimeSampler) (F : (lam : ℕ) → ModulusFactoringCircuit (cycleT lam)),
    factorBudget F →
    ¬ Negligible (fun lam =>
      if KeyCycleDefined P lam then factoringCircuitSuccess P (cycleT lam) (F lam) else 0) →
    ¬ KeyCycleAssumption P) ∧
  (∀ (P : PrimeSampler) (B : Polynomial ℕ),
    (∀ t ∈ P.lengths, ∀ p, some p ∈ (ProbComp.eval (P.run t)).support →
      ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ≤ B.eval t) →
    (∃ size : Polynomial ℕ, ∀ t : ℕ,
      ((∃ ell, ddhDefined P ell ∧ seT ell = t) ∨
        (∃ lam, KeyCycleDefined P lam ∧ cycleT lam = t)) →
      ∃ F : ModulusFactoringCircuit t,
        4 * t + F.size ≤ size.eval t ∧ 1 / 2 ≤ factoringCircuitSuccess P t F) ∧
    ((∃ t₁, P.CoversFourthPowersFrom t₁) →
      (∀ eps : ℝ, 0 < eps → eps < 1 → ¬ SEDDHAssumption P seT eps) ∧ ¬ KeyCycleAssumption P)) ∧
  (∀ (P : PrimeSampler) (t z : ℕ), t ∈ P.lengths → z.Prime →
    atomMass P t z ≤
      ((P.modulusLaw t).toOuterMeasure
        {o | ∃ pq : ℕ × ℕ, o = some pq ∧ z ∣ pq.1 * pq.2}).toReal) ∧
  (∃ size : Polynomial ℕ, ∀ (P : PrimeSampler) (t z : ℕ), t ∈ P.lengths → z.Prime →
    ∃ F : ModulusFactoringCircuit t,
      4 * t + F.size ≤ size.eval t ∧
      (∀ N : ℕ, List.ofFn (F.eval Boolean.interpretation (BitString.ofList (4 * t)
          (writeBits (4 * t) N))) = writeBits (4 * t) z) ∧
      atomMass P t z ≤ (factoringCircuitSuccess P t F : ℝ)) ∧
  (∀ P : PrimeSampler, P.IsUniform → P.CoversFourthPowersFrom 64)

end LevelledHE.Statements

end
