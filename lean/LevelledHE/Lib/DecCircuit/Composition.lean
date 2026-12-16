module

public import LevelledHE.Defs.AppCircuit
public import CslibFrontier.Computability.Circuit.Pi

/-! Composition bounds for the depth over all gates, including unused ones. -/

@[expose] public section

namespace LevelledHE.Lib.DecCircuit

open Cslib.Circuits

variable {σ : Signature} {n m k p g₁ g₂ : ℕ}

/-- Feeding a continuation with wires of depth at most `d` increases the depths
of its gates by at most `d`. The original gates keep their depth. -/
theorem program_depth_append_le (P : Program σ n g₁) (Q : Program σ k g₂)
    (feed : Fin k → Wire n g₁) {d : ℕ} (hfeed : ∀ i, P.wireDepths (feed i) ≤ d) :
    (P.append feed Q).depth ≤ max P.depth (Q.depth + d) := by
  apply (Program.depth_le_iff _).2
  intro j
  induction j using Fin.addCases with
  | left i =>
    rw [← Program.wireDepths_gateWire, ← Wire.castAdd_gate,
      Program.wireDepths_append_castAdd]
    exact (P.wireDepths_le_depth (.gate i)).trans (le_max_left _ _)
  | right i =>
    rw [← Program.wireDepths_gateWire, ← Program.appendedWire_gate (feed := feed)]
    exact (P.wireDepths_append_appendedWire_le feed hfeed Q (.gate i)).trans
      ((Nat.add_le_add_right (Q.wireDepths_le_depth (.gate i)) d).trans (le_max_right _ _))

/-- Sequential composition adds bounds on the depth of all gates. -/
theorem program_depth_comp_le (D : Circuit σ m p) (C : Circuit σ n m) :
    (D.comp C).program.depth ≤ D.program.depth + C.program.depth := by
  rw [Circuit.program_comp]
  exact (program_depth_append_le C.program D.program C.outputs
    (fun i => C.program.wireDepths_le_depth (C.outputs i))).trans
    (max_le (Nat.le_add_left _ _) le_rfl)

/-- Parallel circuits on the same inputs preserve the larger program depth. -/
theorem program_depth_parallel_le (C : Circuit σ n m) (D : Circuit σ n p) :
    (C.append D).program.depth ≤ max C.program.depth D.program.depth := by
  change (C.program.append Wire.input D.program).depth ≤ _
  simpa only [Nat.add_zero] using
    (program_depth_append_le C.program D.program Wire.input (d := 0)
      fun i => (Program.wireDepths_input C.program i).le)

/-- A family of circuits on common inputs can be evaluated at their common
depth bound, counting every gate in the composed program. -/
theorem program_depth_pi_le (C : Fin m → Circuit σ n 1) {d : ℕ}
    (hC : ∀ j, (C j).program.depth ≤ d) :
    (Circuit.pi C).program.depth ≤ d := by
  induction m with
  | zero =>
    exact Nat.zero_le d
  | succ m ih =>
    rw [Circuit.pi]
    exact (program_depth_parallel_le _ _).trans (max_le (ih _ fun j => hC _) (hC _))

end LevelledHE.Lib.DecCircuit

end
