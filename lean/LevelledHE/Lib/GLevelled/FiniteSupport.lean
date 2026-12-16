module

public import LevelledHE.Lib.GLevelled.ProgramFacts

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open Cslib Cslib.Probability Cslib.Quantum
open G
open P2 (Density QWord CircuitImplementation QuantumCircuit PrimitiveCode)

variable {α β : Type} {b width n : ℕ}

private theorem finite_map_support (law : PMF α) (h : law.support.Finite) (f : α → β) :
    (law.map f).support.Finite := by
  rw [PMF.support_map]
  exact h.image _

private theorem finite_bind_support (law : PMF α) (h : law.support.Finite) (f : α → PMF β)
    (hNext : ∀ a ∈ law.support, (f a).support.Finite) : (law.bind f).support.Finite := by
  rw [PMF.support_bind]
  exact h.biUnion hNext

theorem finite_measure_support {ι A : Type} [Fintype ι] [DecidableEq ι]
    [Finite A] [DecidableEq A] (ρ : Density ι) (read : ι → A) :
    (ρ.measure read).support.Finite := by
  rw [Density.measure, PMF.support_bindOnSupport]
  exact Set.finite_iUnion fun a => Set.finite_iUnion fun ha => by rw [PMF.support_pure]; exact Set.finite_singleton _

private theorem finite_runOp_support {R : Type} [Fintype R] [DecidableEq R]
    (op : P2.ElementaryOp) (valid : op.WellFormed n) (ρ : Density (QWord n × R)) :
    (QuantumCircuit.runOp op valid ρ).support.Finite := by
  cases op with
  | gate g =>
    simp only [QuantumCircuit.runOp, PMF.support_pure]
    exact Set.finite_singleton _
  | measure j =>
    simpa only [QuantumCircuit.runOp] using finite_map_support _ (finite_measure_support ρ
      (fun x => x.1 ⟨j, valid⟩)) (fun (bit, post) => (some bit, post))

private theorem finite_circuit_support {R : Type} [Fintype R] [DecidableEq R]
    (C : QuantumCircuit n) (ρ : Density (QWord n × R)) : (C.run ρ).support.Finite := by
  classical
  unfold QuantumCircuit.run
  generalize List.finRange C.steps.length = indices
  generalize hi : PMF.pure ([], ρ) = initial
  have hInit : initial.support.Finite := by
    subst initial
    rw [PMF.support_pure]
    exact Set.finite_singleton _
  clear hi
  induction indices generalizing initial with
  | nil => exact hInit
  | cons i indices ih =>
    rw [List.foldl_cons]
    apply ih
    apply finite_bind_support _ hInit
    intro a _
    obtain ⟨history, state⟩ := a
    dsimp only
    split
    · exact finite_map_support _ (finite_runOp_support _ _ _) _
    · rw [PMF.support_pure]
      exact Set.finite_singleton _

private theorem finite_implementation_support {input retained outcomes : ℕ} {R : Type}
    [Fintype R] [DecidableEq R] (I : CircuitImplementation input retained outcomes)
    (ρ : Density (QWord input × R)) : (I.runWithRecord ρ).support.Finite := by
  unfold CircuitImplementation.runWithRecord
  exact finite_map_support _ (finite_circuit_support _ _) _

theorem finite_runLocal_support {R : Type} [Fintype R] [DecidableEq R]
    (schedule : FixedSchedule b width) (ideal : Gate (b + width + width))
    (ρ : Density (QWord (b + width + width) × R)) :
    (schedule.runLocal ideal ρ).support.Finite := by
  cases schedule with
  | exact =>
    rw [FixedSchedule.runLocal, PMF.support_pure]
    exact Set.finite_singleton _
  | implemented c =>
    exact finite_map_support _ (finite_implementation_support c ρ) _
  | taped m select =>
    simp only [FixedSchedule.runLocal, BitString.eval_sampleList]
    apply finite_bind_support
    · unfold BitString.uniformList
      exact finite_map_support _ (Set.toFinite _) _
    · intro tape _
      exact finite_map_support _ (finite_implementation_support (select tape) ρ) _

/-- Finite procedure trees and finite per-call implementation circuits have a finite
joint law, even though their residual density matrices lie in an infinite type. -/
theorem finite_runJointFrom_support (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) (prog : P2.Program b width n α)
    (ρ : Density (QWord n)) (history record : List Bool) :
    (Program.runJointFrom ideal schedule prog ρ history record).support.Finite := by
  classical
  induction prog generalizing ρ history record with
  | done a =>
    rw [Program.runJointFrom, PMF.support_pure]
    exact Set.finite_singleton _
  | gate g valid next ih => exact ih _ _ _
  | measure i next ih =>
    rw [Program.runJointFrom]
    refine finite_bind_support _ (finite_measure_support ρ _) _ ?_
    rintro ⟨bit, post⟩ _
    exact ih bit post _ _
  | primitive code wires next ih =>
    cases code with
    | action =>
      rw [Program.runJointFrom]
      apply finite_bind_support
      · unfold PrimitiveCode.placeRun
        exact finite_map_support _ (finite_runLocal_support schedule ideal _) _
      · rintro ⟨outcomes, post⟩ _
        exact ih Fin.elim0 post _ _
    | fourier => exact ih Fin.elim0 ρ _ _
    | rotated => exact ih (fun _ => false) ρ _ _

end LevelledHE.Lib.GLevelled
end
