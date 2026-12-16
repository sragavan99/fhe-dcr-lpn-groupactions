module

public import LevelledHE.Defs.P2.Implementations

/-!
# Exact and implemented procedure semantics

Paper-v2 p2_setup.tex at f625dadd, `lem:p2-implement`. The procedure controller uses its own
measurements and the designated outcomes of the primitives. Implemented execution also returns
the chronological record of all measurements for the multi-hop strategy (L39).
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib.Quantum

/-- The basis of the qubits outside a placed operation. -/
abbrev OutsideWires {n input : ℕ} (wires : Fin input ↪ Fin n) :=
  {j // ¬∃ i, wires i = j} → Bool

namespace PrimitiveCode

variable {κ p input retained outcomes n : ℕ}

/-- Re-embed the retained subsystem in the input slot. A rotated measurement discards its qubit
and returns a fresh zero slot to the procedure's fixed-size register. -/
noncomputable def restore {R : Type*} [Fintype R]
    (code : PrimitiveCode κ p input retained outcomes) (ρ : Density (QWord retained × R)) :
    Density (QWord input × R) :=
  match code with
  | .fourier => ρ
  | .action => ρ
  | .rotated _ _ => (Density.basis (fun _ : Fin 1 => false)).tensor ρ.discardFirst

/-- Run a local primitive in the procedure's qubit register, keeping the unused wires as its
reference and preserving their order when writing back the result. -/
noncomputable def placeRun {β : Type} (code : PrimitiveCode κ p input retained outcomes)
    (wires : Fin input ↪ Fin n)
    (run : Density (QWord input × OutsideWires wires) →
      PMF (β × Density (QWord retained × OutsideWires wires)))
    (ρ : Density (QWord n)) : PMF (β × Density (QWord n)) := by
  classical
  exact (run (ρ.reindex (splitEquiv wires).symm)).map fun (outcome, post) =>
    (outcome, (code.restore post).reindex (splitEquiv wires))

/-- An exact primitive call inside a procedure. -/
noncomputable def placeExact (D : GroupAction κ) (code : PrimitiveCode κ D.pointBits input retained outcomes)
    (wires : Fin input ↪ Fin n) (ρ : Density (QWord n)) :
    PMF (QWord outcomes × Density (QWord n)) := by
  classical
  exact code.placeRun wires (code.exact D rfl) ρ

end PrimitiveCode

/-- Select a circuit for each primitive call from its instruction index and controller record. -/
abbrev CircuitSchedule (κ p : ℕ) :=
  ℕ → List Bool → {input retained outcomes : ℕ} →
    PrimitiveCode κ p input retained outcomes → CircuitImplementation input retained outcomes

/-- The exact primitive semantics is the schedule with per-call error zero (L38). The
implemented case selects gate circuits without imposing an exact compilation requirement. -/
inductive ImplementationSchedule (κ p : ℕ) where
  | exact
  | implemented (select : CircuitSchedule κ p)

/-- A fixed schedule for correctness (L41). The installed circuit is selected by the primitive
code and its parameters. The exact case uses the exact operation at every call. -/
inductive FixedSchedule (κ p : ℕ) where
  | exact
  | implemented (select : {input retained outcomes : ℕ} →
      PrimitiveCode κ p input retained outcomes → CircuitImplementation input retained outcomes)

/-- Embed a fixed schedule into the general procedure interpreter's schedule interface. -/
def FixedSchedule.toImplementationSchedule {κ p : ℕ} :
    FixedSchedule κ p → ImplementationSchedule κ p
  | .exact => .exact
  | .implemented select => .implemented (fun _ _ {_ _ _} code => select code)

/-- Semantics of a placed primitive within a procedure, with access to the current path's
instruction number and measurement record. -/
abbrev RunPrimitive (κ p n : ℕ) :=
  ℕ → List Bool → {input retained outcomes : ℕ} →
    PrimitiveCode κ p input retained outcomes → (Fin input ↪ Fin n) →
    Density (QWord n) → PMF (QWord outcomes × Density (QWord n))

namespace Program

variable {κ p n : ℕ} {α : Type}

/-- Interpret a program with the given primitive-call semantics, returning the controller record,
its output and the final joint density matrix. -/
noncomputable def runWith (execute : RunPrimitive κ p n) :
    Program κ p n α → Density (QWord n) → ℕ → List Bool →
      PMF (List Bool × α × Density (QWord n))
  | .done a, ρ, _, history => PMF.pure (history, a, ρ)
  | .gate code valid next, ρ, step, history =>
      runWith execute next (ρ.applyUnitary (code.matrix valid)) (step + 1) history
  | .measure wire next, ρ, step, history =>
      (ρ.measure (fun w => w wire)).bind fun (bit, post) =>
        runWith execute (next bit) post (step + 1) (history ++ [bit])
  | .primitive code wires next, ρ, step, history =>
      (execute step history code wires ρ).bind fun (bits, post) =>
        runWith execute (next bits) post (step + 1) (history ++ List.ofFn bits)

/-- Run a program with the exact Fourier transform, coherent action and rotated measurements. -/
noncomputable def runExact (D : GroupAction κ) (prog : Program κ D.pointBits n α)
    (ρ : Density (QWord n)) : PMF (List Bool × α × Density (QWord n)) :=
  prog.runWith (fun _ _ => PrimitiveCode.placeExact D) ρ 0 []

/-- Execute with circuit implementations and return both the controller record and the full
chronological record. The designated outcomes select the continuation. They already occur in
the circuit's own record, which contributes each performed measurement exactly once. -/
noncomputable def runImplemented (select : CircuitSchedule κ p) :
    Program κ p n α → Density (QWord n) → ℕ → List Bool → List Bool →
      PMF (List Bool × List Bool × α × Density (QWord n))
  | .done a, ρ, _, history, record => PMF.pure (history, record, a, ρ)
  | .gate code valid next, ρ, step, history, record =>
      runImplemented select next (ρ.applyUnitary (code.matrix valid)) (step + 1) history record
  | .measure wire next, ρ, step, history, record =>
      (ρ.measure (fun w => w wire)).bind fun (bit, post) =>
        runImplemented select (next bit) post (step + 1) (history ++ [bit]) (record ++ [bit])
  | .primitive code wires next, ρ, step, history, record => by
      classical
      exact (code.placeRun wires (select step history code).runWithRecord ρ).bind
        fun ((measurements, bits), post) =>
          runImplemented select (next bits) post (step + 1) (history ++ List.ofFn bits)
            (record ++ measurements)

/-- Proof obligation of the fill for the bundle and closed proofs. A placed implemented run
under a fixed schedule has the standalone law with the outside state tensored into each branch
and with the controller history and full record prefixed. The exact case uses
`Program.RunExactRewireTensor`. -/
noncomputable def RunFixedRewireTensor : Prop :=
  ∀ {κ p n total : ℕ} {α : Type} (prog : Program κ p n α) (wires : Fin n ↪ Fin total)
    (localState : Density (QWord n)) (outside : Density (OutsideWires wires))
    (schedule : FixedSchedule κ p) (step : ℕ) (history record : List Bool),
    match schedule.toImplementationSchedule with
    | .exact => True
    | .implemented select =>
        let joint := (localState.tensor outside).reindex (splitEquiv wires)
        (prog.rewire wires).runImplemented select joint step history record =
          (prog.runImplemented select localState 0 [] []).map fun (h, r, output, state) =>
            (history ++ h, record ++ r, output,
              (state.tensor outside).reindex (splitEquiv wires))

/-- On each branch of positive probability in the exact run, the input of each primitive call
is supported on the primitive's specified subspace. -/
noncomputable def SupportedCalls (D : GroupAction κ) :
    Program κ D.pointBits n α → Density (QWord n) → Prop
  | .done _, _ => True
  | .gate g valid next, ρ => SupportedCalls D next (ρ.applyUnitary (g.matrix valid))
  | .measure wire next, ρ =>
      ∀ result ∈ (ρ.measure fun w => w wire).support, SupportedCalls D (next result.1) result.2
  | .primitive code wires next, ρ => by
      classical
      exact ((ρ.reindex (splitEquiv wires).symm).SupportedOn
        {x | x.1 ∈ code.inputBasis D rfl}) ∧
        ∀ result ∈ (code.placeExact D wires ρ).support, SupportedCalls D (next result.1) result.2

/-- The per-call error test for the circuit schedule, starting from a controller prefix. -/
noncomputable def CircuitsHaveError (D : GroupAction κ)
    (select : CircuitSchedule κ D.pointBits) (ε : ℝ) :
    Program κ D.pointBits n α → ℕ → List Bool → Prop
  | .done _, _, _ => True
  | .gate _ _ next, step, history => CircuitsHaveError D select ε next (step + 1) history
  | .measure _ next, step, history =>
      ∀ bit, CircuitsHaveError D select ε (next bit) (step + 1) (history ++ [bit])
  | .primitive code _ next, step, history =>
      code.HasError D rfl (select step history code) ε ∧
        ∀ bits, CircuitsHaveError D select ε (next bits) (step + 1)
          (history ++ List.ofFn bits)

/-- Every selected implementation meets the error bound. This condition ranges over the
program's call sites on every outcome path. -/
noncomputable def ImplementationsHaveError (D : GroupAction κ)
    (schedule : ImplementationSchedule κ D.pointBits) (ε : ℝ)
    (prog : Program κ D.pointBits n α) (step : ℕ) (history : List Bool) : Prop :=
  match schedule with
  | .exact => 0 ≤ ε
  | .implemented select => CircuitsHaveError D select ε prog step history

/-- Proof obligation of the fill for the bundle and closed proofs. For a fixed schedule,
the per-call error certificate is invariant under rewiring and changes of the starting step
and controller history. A sequential composition has the certificate exactly when its first
program and the continuation at each of its leaves do. -/
noncomputable def ImplementationsHaveErrorRewireBind : Prop :=
  ∀ {κ : ℕ} (D : GroupAction κ) (schedule : FixedSchedule κ D.pointBits) (ε : ℝ),
    let implementation := schedule.toImplementationSchedule
    (∀ {n total : ℕ} {α : Type} (prog : Program κ D.pointBits n α) (wires : Fin n ↪ Fin total)
      (step localStep : ℕ) (history localHistory : List Bool),
      (prog.rewire wires).ImplementationsHaveError D implementation ε step history ↔
        prog.ImplementationsHaveError D implementation ε localStep localHistory) ∧
    (∀ {n : ℕ} {α β : Type} (prog : Program κ D.pointBits n α)
      (next : α → Program κ D.pointBits n β)
      (step localStep : ℕ) (history localHistory : List Bool),
      (prog.bind next).ImplementationsHaveError D implementation ε step history ↔
        prog.ImplementationsHaveError D implementation ε localStep localHistory ∧
          prog.AllLeaves (fun output => (next output).ImplementationsHaveError D implementation ε
            localStep localHistory))

end Program

namespace Procedure

variable {κ p : ℕ} {α : Type}

/-- A procedure begins with all its qubits freshly prepared in the zero state. -/
noncomputable def initialState (proc : Procedure κ p α) : Density (QWord proc.qubits) :=
  Density.basis (fun _ => false)

/-- The joint law of all outcomes and the output with exact primitives. -/
noncomputable def runExact (D : GroupAction κ) (p : Procedure κ D.pointBits α) :
    PMF (List Bool × α) :=
  (p.program.runExact D p.initialState).map fun (history, output, _) => (history, output)

/-- The controller record and output at a schedule, as used in the implementation transfer. -/
noncomputable def runWithSchedule (D : GroupAction κ)
    (schedule : ImplementationSchedule κ D.pointBits) (proc : Procedure κ D.pointBits α) :
    PMF (List Bool × α) :=
  match schedule with
  | .exact => proc.runExact D
  | .implemented select =>
      (proc.program.runImplemented select proc.initialState 0 [] []).map
        fun (history, _, output, _) => (history, output)

/-- The full record and output at a schedule. This record is exposed to the multi-hop strategy. -/
noncomputable def runWithScheduleRecorded (D : GroupAction κ)
    (schedule : ImplementationSchedule κ D.pointBits) (proc : Procedure κ D.pointBits α) :
    PMF (List Bool × α) :=
  match schedule with
  | .exact => proc.runExact D
  | .implemented select =>
      (proc.program.runImplemented select proc.initialState 0 [] []).map
        fun (_, record, output, _) => (record, output)

/-- Both record projections give the same classical output law. -/
theorem runWithSchedule_output (D : GroupAction κ) (schedule : ImplementationSchedule κ D.pointBits)
    (proc : Procedure κ D.pointBits α) :
    (proc.runWithScheduleRecorded D schedule).map Prod.snd =
      (proc.runWithSchedule D schedule).map Prod.snd := by
  cases schedule <;> simp [runWithScheduleRecorded, runWithSchedule, PMF.map_comp, Function.comp_def]

end Procedure

end LevelledHE.P2
