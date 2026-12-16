module

public import LevelledHE.Defs.P2.LevelledHybrids

/-!
# One use of an advised adversary

Paper-v2 p2_levelled.tex at f625dadd, `lem:p2-lpn-hybrid` and `lem:p2-action-hybrid`.
The reduction is a circuit over the same elementary gate set. The suffix contains the
adversary's instructions in order, on one copy of its quantum advice. The prefix has access
to the classical challenge and its own fresh qubits, and prepares the adversary's classical
input. The adversary's work qubits stay fresh until its suffix runs.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib.Probability

/-- The register width of an advised test. -/
def QuantumTest.qubits (A : QuantumTest) : ℕ :=
  (A.inputQubits + A.adviceQubits) + A.workQubits

/-- The raw wire numbers read or written by an elementary operation. -/
def ElementaryOp.wireNumbers : ElementaryOp → List ℕ
  | .gate (.h i) | .gate (.t i) | .measure i => [i]
  | .gate (.cnot i j) => [i, j]

/-- Rename a step's wires and shift its classical control by the prefix length. -/
def QuantumStep.place (rename : ℕ → ℕ) (offset : ℕ) (step : QuantumStep) : QuantumStep :=
  let control := step.1.map fun (i, bit) => (offset + i, bit)
  let op := match step.2 with
    | .gate (.h i) => ElementaryOp.gate (.h (rename i))
    | .gate (.t i) => ElementaryOp.gate (.t (rename i))
    | .gate (.cnot i j) => ElementaryOp.gate (.cnot (rename i) (rename j))
    | .measure i => ElementaryOp.measure (rename i)
  (control, op)

/-- Read the renaming of an in-range source wire. The default is unused on valid circuit codes. -/
def placedWireNumber {n m : ℕ} (wires : Fin n ↪ Fin m) (i : ℕ) : ℕ :=
  if h : i < n then (wires ⟨i, h⟩).val else 0

/-- The setup of the reduction uses the same advice density matrix, on the same advice wires
after renaming, and runs the given adversary exactly once as its final instruction segment. -/
def QuantumTest.RunsOnce (B A : QuantumTest) : Prop :=
  ∃ (wires : Fin A.qubits ↪ Fin B.qubits) (prefixLength : ℕ)
    (adviceWidth : B.adviceQubits = A.adviceQubits),
    (adviceWidth ▸ B.advice) = A.advice ∧
    (∀ i : Fin A.adviceQubits,
      ∀ h : A.inputQubits + i.val < A.qubits,
        (wires ⟨A.inputQubits + i.val, h⟩).val = B.inputQubits + i.val) ∧
    (∀ i, B.inputQubits ≤ (wires i).val) ∧
    prefixLength ≤ B.circuit.steps.length ∧
    (∀ step ∈ B.circuit.steps.take prefixLength,
      ∀ wire ∈ step.2.wireNumbers, ∀ i : Fin A.qubits,
        A.inputQubits ≤ i.val → wire ≠ (wires i).val) ∧
    B.circuit.steps.drop prefixLength =
      A.circuit.steps.map (QuantumStep.place (placedWireNumber wires) prefixLength) ∧
    B.output.val.val = prefixLength + A.output.val.val

/-- A reduction has the same advice and suffix as the adversary. On every challenge of the
specified input width its law is the result of running the selected capped view preprocessor
and then the adversary on that classical word. -/
def QuantumTest.ReducesWith (B A : QuantumTest) (encoding : LevelledViewEncoding)
    (prepare : List Bool → PMF (List Bool)) : Prop :=
  B.RunsOnce A ∧
    ∀ input : List Bool, input.length = B.inputQubits →
      B.run input = (prepare input).bind (fun w => A.run (encoding.input A w))

end LevelledHE.P2

end
