module

public import LevelledHE.Defs.G.ClosedCycle
public import LevelledHE.Defs.G.ClosedEval

@[expose] public section

namespace LevelledHE.Statements

open G Cslib.Crypto Cslib.Probability Filter
open scoped NNReal

/-- `lem:g-cycle-game`, paper-v3 g_cycle.tex at 42f397fa.
Setup failure contributes equally to the two acceptance probabilities. On success the
conditioned experiment is within `(J + 4) * 2^(-b²)` of the exact game followed by `Π`.
The total-variation bound is on the raw framed IND-CPA words and holds after deterministic
padding to any test width by data processing. The fixed-width fields of the flat game
encode the tuple injectively on supported descriptions.
The encodings support polynomial preprocessing in both directions, with the same advice
and a single execution of the given adversary. The IND-CPA advantages use the same input
padding as the scheme's experiment. -/
def lem_g_cycle_game : Prop :=
  ∀ F : ActionFamily,
    let E := closedScheme F
    (∀ᶠ lam : ℕ in atTop,
      let p := G.params lam
      let f := (F.setupFailure p.b).toReal
      let exactLaw := closedCycleGame F p
      let actual := E.indCPALaw lam ()
      let conditioned := closedConditionedINDCPA F p
      let ideal := fun bit => (exactLaw bit).bind (closedCyclePublish F p)
      F.SetupSucceeds p.b ∧ f ≤ 1 / 2 ∧
      (∀ bit, CloseTo (conditioned bit) (ideal bit) (closedCycleSamplingError p) ∧
        ∀ word ∈ (exactLaw bit).support, word.length = closedCycleWidth F p ∧
          ∀ view ∈ (closedCyclePublish F p word).support, closedCycleFromINDCPA F p view = word) ∧
      ∀ A : P2.QuantumTest,
        let pad := P2.QuantumTest.padInput A.inputQubits
        let advantage := fun (law : Bool → PMF (List Bool)) =>
          A.advantage ((law true).map pad) ((law false).map pad)
        ∃ adv : ℝ≥0, adv = advantage conditioned ∧
          (advantage actual : ℝ) = (1 - f) * adv ∧
          |(adv : ℝ) - (advantage ideal : ℝ)| ≤ 2 * (closedCycleSamplingError p : ℝ)) ∧
    Negligible (fun lam => closedCycleSamplingError (G.params lam)) ∧
    (∀ A : P2.QuantumTest.Family, P2.QuantumTest.PolynomialSize A →
      ∃ B : P2.QuantumTest.Family, P2.QuantumTest.PolynomialSize B ∧
        (∀ lam,
          let p := G.params lam
          F.SetupSucceeds p.b → (B lam).inputQubits = closedCycleWidth F p) ∧
        ∀ᶠ lam : ℕ in atTop,
          let p := G.params lam
          (B lam).RunsOnce (A lam) ∧
          ∀ word, word.length = closedCycleWidth F p →
            (B lam).run word = (closedCyclePublish F p word).bind
              (fun view => (A lam).run (P2.QuantumTest.padInput (A lam).inputQubits view))) ∧
    (∀ A : P2.QuantumTest.Family, P2.QuantumTest.PolynomialSize A →
      ∃ B : P2.QuantumTest.Family, P2.QuantumTest.PolynomialSize B ∧
        ∀ᶠ lam : ℕ in atTop,
          let p := G.params lam
          (B lam).RunsOnce (A lam) ∧
          ∀ bit, P2.QuantumTest.Fits (B lam).inputQubits (E.indCPALaw lam () bit) ∧
            ∀ word ∈ (E.indCPALaw lam () bit).support,
              (B lam).run (P2.QuantumTest.padInput (B lam).inputQubits word) =
                (A lam).run (closedCycleFromINDCPA F p word)) ∧
    (E.INDCPA (fun _ => ()) ↔ KeyCycleAssumption F)

end LevelledHE.Statements
