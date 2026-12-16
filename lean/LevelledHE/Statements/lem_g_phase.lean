module

public import LevelledHE.Defs.G.TransitionCost
public import LevelledHE.Defs.G.TransitionLaws

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.G Cslib.Quantum
open LevelledHE.P2 (PointPair Density OutsideWires bitNat PrimitiveCode)

/-- `lem:g-phase`, paper-v3 g_transition.tex at 42f397fa. For fixed pairs with shifts `a + βₖ`
and fixed coefficients `ψ_k`, the fresh-tape output for the header and accumulator of Phase
has the form `(1 - p) · ϱ₀ + p · ϱ₁`, with the stated phase ensemble `ϱ₀` and bad weight
`p ≤ 0.005`. The exact budget counts actor exhaustion, wrong label estimates and exhausted
terms. The fresh-tape budget adds `M · 2^(-b²)` for trial cap `M`. For general fixed schedules,
the joint law of the controller history, optional header and retained qubit has trace distance
at most `M · ε` from the exact run for per-call error `ε` (L38, L41, L61).
The distance sums over subnormalized qubit blocks, with finitely many nonzero blocks by
the controller's operation bound. Lane formation is a common continuation on this recorded
state, with the same budget at the paper's precision. The placed law gives the same Phase
execution on fresh wires beside an independent outside register. -/
def lem_g_phase : Prop :=
  ∀ F : ActionFamily, PhaseWorkBound F ∧
  ∀ (b : ℕ) (D : GroupAction b), F.ValidDescription D → CohBound F.coh (F.tapeBits b) D →
  ∀ (J v m : ℕ), 1 ≤ J → 2 ≤ v → J ≤ 2 ^ v → v ^ 4 + 8 ≤ b → m ≤ J →
  ∀ (a : D.Group) (pairs : Fin m → PointPair D.Point) (bits : Fin m → Bool)
    (coefficients : Fin m → ℚ),
    (∀ k, HasHiddenShift D (pairs k) (a + (bitNat (bits k) : D.Group))) →
    (∀ k, 0 ≤ coefficients k ∧ coefficients k < 1) →
    let terms := List.ofFn fun k => (pairs k, coefficients k)
    let proc := phaseProcedure D J v terms
    let exact := phaseOutputLaw D .exact J v terms
    let taped := phaseOutputLaw D (FixedSchedule.ofCoh F b D.pointBits D.pp (F.tapeBits b)) J v terms
    let target := phaseTarget coefficients bits
    let tolerance := phaseTolerance J D.order
    let idealError := phaseExactError b J v
    let totalError := idealError + (phaseTrialCap J v : ℝ) * actionError b
    m * phaseTermCap J v ≤ phaseTrialCap J v ∧
    proc.program.maxOperations true ≤ m * phaseTermCap J v ∧
    Program.OnlyAction proc.program ∧ proc.program.SupportedCalls D.toGroupAction proc.initialState ∧
    PhaseMixture exact a target tolerance idealError ∧
    PhaseMixture taped a target tolerance totalError ∧ totalError ≤ 1 / 200 ∧
    (∀ (schedule : FixedSchedule b D.pointBits) (ε : ℝ), schedule.HasError (D := D) ε →
      let accumulator : Fin proc.qubits := by
        simp only [proc, phaseProcedure, List.length_map]
        exact phaseAccumulator b D.pointBits J v terms.length
      let recorded := fun (s : FixedSchedule b D.pointBits) =>
        PrimitiveCode.recordedState <|
          (G.Program.runController D s proc.program proc.initialState).map fun (history, header, state) =>
            ((history, header),
              if header.isSome then retainQubit accumulator state else Density.basis (fun _ => false))
      let block := fun (s : FixedSchedule b D.pointBits) (record : List Bool × Option D.Group) =>
        (recorded s).submatrix (Prod.mk record) (Prod.mk record)
      (∑' record, traceDistance (block schedule record) (block .exact record)) ≤
        (phaseTrialCap J v : ℝ) * ε) ∧
    ∀ (schedule : FixedSchedule b D.pointBits) (n : ℕ) (wires : Fin proc.qubits ↪ Fin n)
      (outside : Density (OutsideWires wires)),
      let joint := (proc.initialState.tensor outside).reindex (splitEquiv wires)
      let placed := proc.program.rewire wires
      placed.SupportedCalls D.toGroupAction joint ∧
        Program.runJoint D schedule placed joint =
          (Program.runJoint D schedule proc.program proc.initialState).map
            (fun (history, record, output, state) =>
              (history, record, output, (state.tensor outside).reindex (splitEquiv wires)))

end LevelledHE.Statements
