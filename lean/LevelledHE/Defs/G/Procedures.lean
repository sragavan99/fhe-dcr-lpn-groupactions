module

public import LevelledHE.Defs.G.Family
public import LevelledHE.Defs.P2.Procedures

/-! # Fixed schedules for procedures whose sole primitive is the coherent action -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Probability Cslib.Quantum P2

/-- A circuit for one action call acts on the actor, point and target, with no designated
measurement result for the controller. -/
abbrev ActionImplementation (b width : ℕ) :=
  CircuitImplementation (b + width + width) (b + width + width) 0

/-- A fixed implementation (L41), selected once for the action of this description. In the
tape case, the circuit is determined by a new independent uniform tape at each call. -/
inductive FixedSchedule (b width : ℕ) where
  | exact
  | implemented (circuit : ActionImplementation b width)
  | taped (tapeBits : ℕ) (select : List Bool → ActionImplementation b width)

namespace FixedSchedule

/-- Installed circuits of `lem:g-implement`, using `Coh` and a fresh uniform tape per call.
Ill-formed gate lists have a total identity fallback. `def:g-action` excludes that case on
valid descriptions supplied with a tape of the prescribed length. -/
def ofCoh (F : ActionFamily) (b width : ℕ) (pp : List Bool) (tapeBits : ℕ) :
    FixedSchedule b width :=
  .taped tapeBits fun tape =>
    let circuit := F.coh (pp, tape)
    if h : circuit.WellFormed (b + width + width) then circuit.implementation h
    else (ReversibleCircuit.mk 0 []).implementation (by simp [ReversibleCircuit.WellFormed])

variable {b width : ℕ}

/-- Apply the placed operation before reinserting its wires into the larger procedure. The
outcomes inside a circuit, including tape generation, are retained in chronological order. -/
noncomputable def runLocal {R : Type*} [Fintype R] [DecidableEq R]
    (s : FixedSchedule b width) (ideal : Gate (b + width + width))
    (ρ : Density (QWord (b + width + width) × R)) :
    PMF (List Bool × Density (QWord (b + width + width) × R)) :=
  match s with
  | .exact => PMF.pure ([], ρ.applyUnitary (onFirst ideal))
  | .implemented circuit =>
      (circuit.runWithRecord ρ).map fun ((record, _), state) => (record, state)
  | .taped tapeBits select =>
      (ProbComp.eval (BitString.sampleList tapeBits)).bind fun tape =>
        ((select tape).runWithRecord ρ).map fun ((record, _), state) => (tape ++ record, state)

/-- The trace-distance bound for a scheduled action, including arbitrary entanglement with
outside wires. The controller receives no designated result from the operation (L38). -/
def HasError {b : ℕ} {D : GroupAction b} (s : FixedSchedule b D.pointBits) (ε : ℝ) : Prop :=
  match s with
  | .exact => 0 ≤ ε
  | _ =>
      ∀ (R : Type) [Fintype R] [DecidableEq R]
        (ρ : Density (QWord (b + D.pointBits + D.pointBits) × R)),
        ρ.SupportedOn {x | x.1 ∈ D.coherentBasis} →
        let forget := fun result : List Bool × Density (QWord (b + D.pointBits + D.pointBits) × R) =>
          ((), result.2)
        traceDistance (PrimitiveCode.recordedState ((s.runLocal D.coherentGate ρ).map forget))
          (PrimitiveCode.recordedState (((.exact : FixedSchedule b D.pointBits).runLocal
            D.coherentGate ρ).map forget)) ≤ ε

end FixedSchedule

namespace Program

variable {b width n : ℕ} {α : Type}

/-- The third version uses the shared procedure syntax restricted to coherent action calls. -/
def OnlyAction : P2.Program b width n α → Prop
  | .done _ => True
  | .gate _ _ next => OnlyAction next
  | .measure _ next => ∀ bit, OnlyAction (next bit)
  | .primitive .action _ next => OnlyAction (next Fin.elim0)
  | .primitive _ _ _ => False

/-- Run with explicit controller and full-record prefixes. Tape bits and internal measurements
are visible in the full record. Only the procedure's own measurements select a continuation.
Programs of Part II satisfy `OnlyAction`. The interpreter skips other primitive codes. -/
noncomputable def runJointFrom (ideal : Gate (b + width + width)) (s : FixedSchedule b width) :
    P2.Program b width n α → Density (QWord n) → List Bool → List Bool →
    PMF (List Bool × List Bool × α × Density (QWord n))
  | .done a, ρ, history, record => PMF.pure (history, record, a, ρ)
  | .gate g valid next, ρ, history, record =>
      runJointFrom ideal s next (ρ.applyUnitary (g.matrix valid)) history record
  | .measure wire next, ρ, history, record =>
      (ρ.measure (fun w => w wire)).bind fun (bit, post) =>
        runJointFrom ideal s (next bit) post (history ++ [bit]) (record ++ [bit])
  | .primitive code wires next, ρ, history, record =>
      match code with
      | .action => by
          classical
          exact ((PrimitiveCode.action (κ := b) (p := width)).placeRun wires
            (s.runLocal ideal) ρ).bind fun (measurements, post) =>
              runJointFrom ideal s (next Fin.elim0) post history (record ++ measurements)
      | .fourier => runJointFrom ideal s (next Fin.elim0) ρ history record
      | .rotated _ _ => runJointFrom ideal s (next (fun _ => false)) ρ history record

/-- The joint law of both records, the result and the remaining registers. -/
noncomputable def runJoint {b n : ℕ} (D : GroupAction b) (s : FixedSchedule b D.pointBits)
    (prog : P2.Program b D.pointBits n α) (ρ : Density (QWord n)) :
    PMF (List Bool × List Bool × α × Density (QWord n)) :=
  runJointFrom D.coherentGate s prog ρ [] []

/-- The joint law with the controller record and no implementation measurements. -/
noncomputable def runController {b n : ℕ} (D : GroupAction b) (s : FixedSchedule b D.pointBits)
    (prog : P2.Program b D.pointBits n α) (ρ : Density (QWord n)) :
    PMF (List Bool × α × Density (QWord n)) :=
  (runJoint D s prog ρ).map fun (history, _, a, state) => (history, a, state)

end Program

namespace Procedure

variable {b : ℕ} {α : Type}

/-- Run with the stated schedule, recording every measurement visible to the controller. -/
noncomputable def runWithSchedule (D : GroupAction b) (s : FixedSchedule b D.pointBits)
    (proc : P2.Procedure b D.pointBits α) : PMF (List Bool × α) :=
  (Program.runJoint D s proc.program proc.initialState).map fun (history, _, a, _) => (history, a)

/-- Run with the stated schedule, recording every measurement visible to a multi-hop strategy. -/
noncomputable def runWithScheduleRecorded (D : GroupAction b) (s : FixedSchedule b D.pointBits)
    (proc : P2.Procedure b D.pointBits α) : PMF (List Bool × α) :=
  (Program.runJoint D s proc.program proc.initialState).map fun (_, record, a, _) => (record, a)

end Procedure
end LevelledHE.G
