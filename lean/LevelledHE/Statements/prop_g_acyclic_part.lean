module

public import LevelledHE.Defs.G.ClosedCycle

@[expose] public section

namespace LevelledHE.Statements

open G Cslib.Crypto Filter

/-- `prop:g-acyclic-part`, paper-v3 g_cycle.tex at 42f397fa.
The projection retaining `(pp, x, y, c*)` is indistinguishable under DDH alone. The two
reductions use one DDH challenge each, apply the classical action when the bit is one,
and keep the original advice for a single run. -/
def prop_g_acyclic_part : Prop :=
  ∀ (F : ActionFamily) (εA : ℝ), DDHAssumption F εA →
    ∀ A : P2.QuantumTest.Family, P2.QuantumTest.PolynomialSize A →
      (∀ᶠ lam : ℕ in atTop, (A lam).inputQubits = ddhInputWidth F (G.params lam).b) →
      (∃ P : Polynomial ℕ, ∀ᶠ lam : ℕ in atTop,
        let p := G.params lam
        let real := ddhReal F p.b
        let random := ddhRandom F p.b
        let adv := (A lam).advantage (closedAcyclicGame F p true) (closedAcyclicGame F p false)
        closedAcyclicGame F p false = real ∧
        ∃ B : Bool → P2.QuantumTest,
          (∀ bit, (B bit).inputQubits = ddhInputWidth F p.b ∧ (B bit).RunsOnce (A lam) ∧
            (B bit).size ≤ (A lam).size + P.eval lam ∧
            ∀ word ∈ real.support ∪ random.support,
              (B bit).run word = (closedAcyclicPreprocess F p.b bit word).bind (A lam).run) ∧
          (adv : ℝ) ≤ ((B false).advantage real random : ℝ) +
            ((B true).advantage real random : ℝ) + 4 * actionError p.b ∧
          (adv : ℝ) ≤ 2 * 2 ^ (-ddhExponent p.b εA) + 4 * actionError p.b) ∧
      Negligible (fun lam =>
        let p := G.params lam
        (A lam).advantage (closedAcyclicGame F p true) (closedAcyclicGame F p false))

end LevelledHE.Statements
