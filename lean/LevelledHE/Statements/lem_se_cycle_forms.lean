module

public import LevelledHE.Defs.SE.Cycle

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-- `lem:se-cycle-forms`, short-exponent write-up s11_closed.tex at a7d4e8d8.
The exact shift sends the real challenge to a bit-one challenge and preserves the random law.
The additive `2^14 (16t)^2` budget counts Boolean gates. The two circuits have the same input
arity, so the same bound holds for total gates and input wires. Under D1 the shift also has a
polynomial machine certificate and the negligible-advantage implication uses advised machines. -/
def lem_se_cycle_forms : Prop :=
  (∀ P : SE.PrimeSampler, ∀ lam, SE.SetupTests lam →
    let p := SE.params lam
    let shift := SE.keyCycleShift p.t
    (p.t ∈ P.lengths →
      SE.keyCycleCpaGame P lam false = SE.keyCycleGame P lam false ∧
      (SE.keyCycleGame P lam false).map shift = SE.keyCycleCpaGame P lam true ∧
      (SE.keyCycleGame P lam true).map shift = SE.keyCycleGame P lam true) ∧
    (∀ A : List Bool → ProbComp Bool,
      SE.keyCycleCpaAdvantage P lam A ≤
        SE.keyCycleAdvantage P lam (A ∘ shift) + SE.keyCycleAdvantage P lam A) ∧
    ∀ A : Circuit Boolean.signature (SE.keyCycleViewWidth p.t p.J) 1,
      ∃ A' : Circuit Boolean.signature (SE.keyCycleViewWidth p.t p.J) 1,
        A'.size ≤ A.size + SE.keyCycleShiftBudget p.t ∧
        (p.t ∈ P.lengths →
          ∀ word ∈ (SE.keyCycleGame P lam false).support ∪ (SE.keyCycleGame P lam true).support,
            SE.cycleCircuitTest A' word = SE.cycleCircuitTest A (shift word)) ∧
        SE.keyCycleCpaAdvantage P lam (SE.cycleCircuitTest A) ≤
          SE.keyCycleAdvantage P lam (SE.cycleCircuitTest A') +
            SE.keyCycleAdvantage P lam (SE.cycleCircuitTest A)) ∧
  ComputableInPolyTime (fun a : ℕ × List Bool => SE.keyCycleShift a.1 a.2)
    (encProd encUnary encBits) encBits ∧
  (∀ P : SE.PrimeSampler, SE.KeyCycleAssumption P → SE.KeyCycleCpaSecurity P)

end LevelledHE.Statements

end
