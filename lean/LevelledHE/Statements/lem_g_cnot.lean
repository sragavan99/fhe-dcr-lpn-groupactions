module

public import LevelledHE.Defs.P2.Transition

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Quantum LevelledHE.P2

/-- `lem:g-cnot`, paper-v3 g_transition.tex at 42f397fa. Measure the target of a CNOT on
two equatorial qubits. A zero adds the target phase and a one subtracts it, each with
probability one half. -/
def lem_g_cnot : Prop :=
  ∀ ψ φ : ℝ,
    let input := ((equatorialDensity ψ).tensor (equatorialDensity φ)).reindex (splitWord 1 1)
    let after := input.applyUnitary (PaperGate.matrix (.cnot 0 1) (by
      change 0 < 2 ∧ 1 < 2 ∧ (0 : ℕ) ≠ 1
      decide))
    let law := after.measure fun word => word (1 : Fin 2)
    law.map Prod.fst = ProbComp.eval (ProbComp.uniform Bool) ∧
      ∀ result ∈ law.support, WireHasPhase 0 (ψ + fusionSign result.1 φ) result.2

end LevelledHE.Statements
