module

public import LevelledHE.Defs.P2.Family
public import LevelledHE.Defs.P2.Primitives
public import LevelledHE.Defs.P2.Program
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing

/-!
# Circuit implementations of the primitives

Paper-v2 p2_setup.tex at f625dadd, "Implementations". A circuit gets the input registers and
fresh zero ancillas. Retained input wires and designated classical outcomes determine its visible
output. The interpreter discards ancillary and unselected input wires. The execution law also
provides the chronological circuit measurements for the evaluator's visible record (L39).
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Encoding Cslib.Quantum Matrix

/-- Exchange the second and third registers in a triple. -/
def swapLastRegisters (A B C : Type*) : (A × B) × C ≃ (A × C) × B where
  toFun := fun ((a, b), c) => ((a, c), b)
  invFun := fun ((a, c), b) => ((a, b), c)
  left_inv := by rintro ⟨⟨a, b⟩, c⟩; rfl
  right_inv := by rintro ⟨⟨a, c⟩, b⟩; rfl

/-- An implementation acts on the ordered input and zero ancilla registers. The two output
selectors specify the retained input wires and the recorded classical measurements. -/
structure CircuitImplementation (input retained outcomes : ℕ) where
  ancillas : ℕ
  circuit : QuantumCircuit (input + ancillas)
  kept : Fin retained ↪ Fin input
  measured : Fin outcomes ↪ circuit.Output

namespace CircuitImplementation

variable {input retained outcomes : ℕ}

/-- Locate the retained input wires in the circuit's full register. -/
def keptWires (I : CircuitImplementation input retained outcomes) :
    Fin retained ↪ Fin (input + I.ancillas) :=
  I.kept.trans (Fin.castAddEmb I.ancillas)

/-- The serialized implementation, including its ancilla count and ordered output selectors.
Input, retained and outcome widths are fixed by the operation that uses this description. -/
def encode (I : CircuitImplementation input retained outcomes) : List Bool :=
  encProd Turing.MultiTapeTM.encUnary (encProd QuantumCircuit.enc (encProd (encList encNat) (encList encNat)))
    (I.ancillas, I.circuit, List.ofFn (fun i => (I.kept i).val),
      List.ofFn (fun i => (I.measured i).val.val))

/-- Run the circuit on an input that may be entangled with a reference. Return every performed
measurement in order, the designated outcomes used by the procedure, and the retained state. -/
noncomputable def runWithRecord {R : Type*} [Fintype R] [DecidableEq R]
    (I : CircuitImplementation input retained outcomes) (ρ : Density (QWord input × R)) :
    PMF ((List Bool × QWord outcomes) × Density (QWord retained × R)) :=
  let zero := Density.basis (fun _ : Fin I.ancillas => false)
  let initial := (ρ.tensor zero).reindex
    ((Equiv.prodCongr (splitWord input I.ancillas) (Equiv.refl R)).trans (swapLastRegisters _ _ _))
  (I.circuit.run initial).map fun (history, final) =>
    let split := (Equiv.prodCongr (splitEquiv I.keptWires) (Equiv.refl R)).trans
      (swapLastRegisters _ _ _)
    ((history.filterMap id, fun i => (I.measured i).read history),
      (final.reindex split.symm).discardSecond)

/-- The designated outcomes and retained state used in the trace-distance specification. -/
noncomputable def run {R : Type*} [Fintype R] [DecidableEq R]
    (I : CircuitImplementation input retained outcomes) (ρ : Density (QWord input × R)) :
    PMF (QWord outcomes × Density (QWord retained × R)) :=
  (I.runWithRecord ρ).map fun ((_, bits), post) => (bits, post)

end CircuitImplementation

namespace PrimitiveCode

variable {κ p input retained outcomes : ℕ}

/-- The rotation angle of an encoded residue on a power-of-two grid, in turns. -/
noncomputable def gridAngle (gridBits : ℕ) (angle : Fin (2 ^ gridBits)) : ℝ :=
  (angle.val : ℝ) / (2 ^ gridBits : ℕ)

/-- The operation's valid basis subspace. The rotated measurement allows the entire qubit. -/
def inputBasis (D : GroupAction κ) (width : D.pointBits = p)
    (code : PrimitiveCode κ p input retained outcomes) : Set (QWord input) := by
  subst p
  exact match code with
  | .fourier => groupBasis D.orderUpper.le
  | .action => coherentBasis D.orderUpper.le D.pointEncoding
  | .rotated _ _ => Set.univ

/-- Exact semantics of a primitive with its designated outcome and its retained register.
A rotated measurement retains zero local qubits. -/
noncomputable def exact {R : Type*} [Fintype R] [DecidableEq R] (D : GroupAction κ)
    (width : D.pointBits = p) (code : PrimitiveCode κ p input retained outcomes)
    (ρ : Density (QWord input × R)) : PMF (QWord outcomes × Density (QWord retained × R)) := by
  subst p
  exact match code with
  | .fourier =>
      PMF.pure (Fin.elim0, ρ.applyUnitary (onFirst (fourierGate D.orderUpper.le)))
  | .action =>
      PMF.pure (Fin.elim0, ρ.applyUnitary
        (onFirst (coherentActionGate D.orderUpper.le D.pointEncoding D.act)))
  | .rotated bits angle =>
      (rotatedMeasurement (gridAngle bits angle) ρ).map fun (b, ref) =>
        (fun _ => b, (Density.basis (Fin.elim0 : QWord 0)).tensor ref)

/-- The joint classical-quantum matrix of the visible outcome and the retained quantum state.
If several internal branches give that outcome their weighted density matrices are summed in
its diagonal block. -/
noncomputable def recordedState {A ι : Type*} [DecidableEq A] [Fintype ι]
    (law : PMF (A × Density ι)) : Matrix (A × ι) (A × ι) ℂ :=
  Matrix.of fun a b =>
    if a.1 = b.1 then
      ∑' state : Density ι, ((law (a.1, state)).toReal : ℂ) * state.val a.2 b.2
    else 0

/-- The paper's implementation error, measured on the joint classical outcome, retained
register and arbitrary finite reference. The input support restriction applies to the given
primitive even when its registers are entangled with that reference. -/
noncomputable def HasError (D : GroupAction κ) (width : D.pointBits = p)
    (code : PrimitiveCode κ p input retained outcomes)
    (I : CircuitImplementation input retained outcomes) (ε : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Density (QWord input × R)),
    ρ.SupportedOn {x | x.1 ∈ code.inputBasis D width} →
      traceDistance (recordedState (I.run ρ)) (recordedState (code.exact D width ρ)) ≤ ε

end PrimitiveCode

end LevelledHE.P2
