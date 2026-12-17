module

public import LevelledHE.Defs.SE.ClosedCycle

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- `prop:se-acyclic-part`, short-exponent write-up s11_closed.tex at a7d4e8d8.
At parameters in the cycle domain, deleting the table gives the encoded short-exponent DDH law
for the same sampler. The bare cycle implies table-free indistinguishability on that domain.
A marked DDH assumption gives the quantitative advantage bound for table-free PKE, and
negligible sampler bounds give asymptotic IND-CPA security. The regime uses `ell₀ ≤ ell`.
The sufficient λ cutoff in the source is `2^(ceil(ell₀^(2/3))−1)−1`.
Under L72 a single interpreter is fixed before the DDH cutoff. It evaluates the Boolean
circuits, including the two circuits obtained by the shift reduction, within `R^128` steps
and advice bits. The quantitative bounds use that interpreter budget against `2^η`.
Circuit size charges input wires, and the Boolean reduction keeps the written shift overhead. -/
def prop_se_acyclic_part : Prop :=
  ∃ D : AdvisedTest,
  (∀ (ell n R : ℕ) (C : Circuit Boolean.signature n 1), 2 ^ 12 ≤ R →
    1 + ell + n + C.size ≤ 2 * R ^ 40 →
    ∃ advice : List Bool,
      D.SizeAtMostOn ell advice {word | word.length = n} (R ^ 128 : ℕ) ∧
      ∀ word, word.length = n →
        ProbComp.eval (D.atSize ell advice word) = ProbComp.eval (SE.cycleCircuitTest C word)) ∧
  ∀ P : SE.PrimeSampler,
    let ddhReal := SE.seddhReal P SE.seT
    let ddhRandom := SE.seddhRandom P SE.seT
    (∀ lam, SE.KeyCycleDefined P lam →
      let p := SE.params lam
      (SE.keyCycleGame P lam false).map (SE.keyCycleProjection p.t p.J) = ddhReal p.ell ∧
      (SE.keyCycleGame P lam true).map (SE.keyCycleProjection p.t p.J) = ddhRandom p.ell) ∧
    (SE.KeyCycleAssumption P →
      NonuniformlyIndistinguishable (fun lam => SE.tableFreeDDHGame P lam false)
        (fun lam => SE.tableFreeDDHGame P lam true)) ∧
    (∀ lam, SE.KeyCycleDefined P lam →
      let p := SE.params lam
      ∀ A : Circuit Boolean.signature (1 + 20 * p.t) 1,
        ∃ A₀ A₁ : Circuit Boolean.signature (20 * p.t) 1,
          A₀.size ≤ A.size + SE.keyCycleShiftBudget p.t ∧
          A₁.size ≤ A.size + SE.keyCycleShiftBudget p.t ∧
          (∀ word ∈ (ddhReal p.ell).support ∪ (ddhRandom p.ell).support,
            SE.cycleCircuitTest A₀ word = SE.cycleCircuitTest A (true :: word) ∧
            SE.cycleCircuitTest A₁ word = SE.cycleCircuitTest A (true :: SE.keyCycleShift p.t word)) ∧
          (SE.wordAdvantage (SE.acyclicINDCPALaw P lam false) (SE.acyclicINDCPALaw P lam true)
            (SE.cycleCircuitTest A) : ℝ) ≤
            (SE.wordAdvantage (ddhReal p.ell) (ddhRandom p.ell) (SE.cycleCircuitTest A₀) : ℝ) +
            (SE.wordAdvantage (ddhReal p.ell) (ddhRandom p.ell) (SE.cycleCircuitTest A₁) : ℝ) +
            2 * SE.keyCycleSamplingError P p) ∧
    ∀ ε : ℝ, (2 : ℝ) / 3 < ε → ε < 1 → SE.SEDDHAssumption P SE.seT ε →
      (∃ ell₀ : ℕ, SE.SEDDHBoundFrom P SE.seT ε D ell₀ ∧
        ∀ lam, SE.KeyCycleDefined P lam →
          let p := SE.params lam
          let eta := SE.seddhExponent ε p.ell
          let width := 20 * p.t
          ell₀ ≤ p.ell → ∀ R : ℕ, 2 ^ 12 ≤ R → ((R ^ 128 : ℕ) : ℝ) ≤ 2 ^ eta →
            (∀ A : Circuit Boolean.signature width 1,
              1 + p.ell + width + A.size ≤ 2 * R ^ 40 →
              (SE.wordAdvantage (ddhReal p.ell) (ddhRandom p.ell) (SE.cycleCircuitTest A) : ℝ) ≤
                2 ^ (-eta)) ∧
            (∀ A : Circuit Boolean.signature (1 + width) 1,
              let sizeWithShift := 1 + width + A.size + SE.keyCycleShiftBudget p.t
              1 + p.ell + sizeWithShift ≤ 2 * R ^ 40 →
              (sizeWithShift : ℝ) ≤ 2 ^ eta →
              (SE.wordAdvantage (SE.acyclicINDCPALaw P lam false) (SE.acyclicINDCPALaw P lam true)
                (SE.cycleCircuitTest A) : ℝ) ≤ 2 ^ (1 - eta) + 2 * SE.keyCycleSamplingError P p)) ∧
      Negligible (fun lam => Real.toNNReal ((2 : ℝ) ^ (-SE.seddhExponent ε (SE.params lam).ell))) ∧
      (P.NegligibleErrors →
        Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool (SE.acyclicKeyGen P)
          (fun lam pk b => (SE.freshEnc lam pk b).run))

end LevelledHE.Statements

end
