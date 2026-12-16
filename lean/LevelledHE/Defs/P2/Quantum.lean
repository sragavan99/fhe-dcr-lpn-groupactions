module

public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Measurement.Classical
public import CslibFrontier.Foundations.Quantum.Register
public import CslibFrontier.Crypto.Game
public import Cslib.Computability.Encoding.Basic
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-!
# Quantum circuits and quantum adversaries

Paper-v2 prelims.tex at f625dadd, "Quantum circuits and quantum adversaries".
The circuit code fixes the three gates and records a computational-basis measurement as one
operation. The paper allows a non-output operation to be guarded on one earlier measurement,
and applies it if that measurement returns 1. Further classical processing uses circuit gates
and counts toward size. Designated output measurements are unconditional. Lean also allows a
guard on 0, which costs `O(1)` in the paper's model (C27).

D7 (L37) uses the paper's quantum adversary model in Part II. The adversary is one quantum
circuit and density matrix at each parameter. The size counts all its qubits, including its
advice qubits, and all its instructions.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Crypto Cslib.Encoding Cslib.Quantum Matrix
open scoped Kronecker NNReal

/-- The computational basis of an `n`-qubit register. -/
abbrev QWord (n : ℕ) := Fin n → Bool

/-- A normalized, positive semidefinite density matrix. -/
abbrev Density (ι : Type*) [Fintype ι] :=
  {ρ : Matrix ι ι ℂ // IsDensityMatrix ρ}

namespace Density

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The joint density matrix of two independent registers. -/
def tensor (ρ : Density ι) (σ : Density κ) : Density (ι × κ) :=
  ⟨(ρ : Matrix ι ι ℂ) ⊗ₖ (σ : Matrix κ κ ℂ), ρ.property.kronecker σ.property⟩

/-- Reindex computational-basis labels along an equivalence. -/
def reindex (ρ : Density ι) (f : κ ≃ ι) : Density κ :=
  ⟨ρ.val.submatrix f f, ρ.property.submatrix_equiv f⟩

/-- Discard the first component of a joint register. -/
def discardFirst (ρ : Density (ι × κ)) : Density κ :=
  ⟨partialTraceLeft ρ.val, ρ.property.partialTraceLeft⟩

/-- Discard the second component of a joint register. -/
def discardSecond (ρ : Density (ι × κ)) : Density ι :=
  ⟨partialTraceRight ρ.val, ρ.property.partialTraceRight⟩

variable [DecidableEq ι]

/-- The density matrix of a computational-basis state. -/
noncomputable def basis (x : ι) : Density ι :=
  ⟨pureState (ket x), isDensityMatrix_pureState (norm_ket x)⟩

/-- Apply a unitary to a density matrix. -/
noncomputable def applyUnitary (ρ : Density ι) (U : unitaryGroup ι ℂ) : Density ι :=
  ⟨U.val * ρ.val * star U.val, ρ.property.conj_unitary U.property⟩

/-- Measure a computational-basis readout and retain the conditional density matrix. -/
noncomputable def measure {A : Type*} [DecidableEq A] (ρ : Density ι)
    (readout : ι → A) : PMF (A × Density ι) :=
  ((POVM.basis.measureDensity ρ.val ρ.property).map readout).bindOnSupport fun a ha =>
    PMF.pure (a, ⟨normalizeDensity (classicalDensityBranch readout a ρ.val),
      isDensityMatrix_normalize_classicalDensityBranch readout ρ.val ρ.property a ha⟩)

end Density

/-- Split a qubit word into the consecutive registers of the indicated widths. -/
def splitWord (n m : ℕ) : QWord (n + m) ≃ QWord n × QWord m :=
  (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) Bool)

/-- The ordered placement of a one-qubit gate. -/
def oneWire {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Code for exactly the three gates in the paper. The first CNOT wire is the control. -/
inductive PaperGate where
  | h (target : ℕ)
  | t (target : ℕ)
  | cnot (control target : ℕ)
  deriving DecidableEq

/-- Gate wires exist in the register and the two CNOT wires are distinct. -/
def PaperGate.WellFormed (n : ℕ) : PaperGate → Prop
  | .h i | .t i => i < n
  | .cnot i j => i < n ∧ j < n ∧ i ≠ j

/-- Interpret the gate code using the library's H, T and CNOT matrices. -/
noncomputable def PaperGate.matrix {n : ℕ} :
    (g : PaperGate) → g.WellFormed n → Gate n
  | .h i, hi => place (oneWire ⟨i, hi⟩) Gate.hadamard
  | .t i, hi => place (oneWire ⟨i, hi⟩) Gate.phaseT
  | .cnot i j, ⟨hi, hj, hne⟩ => place
      ⟨![⟨i, hi⟩, ⟨j, hj⟩], by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff, eq_comm]⟩ Gate.cnot

/-- Finite encoding of the gate code. -/
def encPaperGate : PaperGate ↪ List Bool :=
  (.trans
    (⟨fun
        | .h i => Sum.inl (Sum.inl i)
        | .t i => Sum.inl (Sum.inr i)
        | .cnot i j => Sum.inr (i, j),
      fun g h heq => by cases g <;> cases h <;> simp_all⟩ :
      PaperGate ↪ (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ))
    (encSum (encSum encNat encNat) (encProd encNat encNat)))

/-- One elementary quantum operation. -/
inductive ElementaryOp where
  | gate (code : PaperGate)
  | measure (target : ℕ)
  deriving DecidableEq

/-- The operation's wires exist and are valid for its gate or measurement. -/
def ElementaryOp.WellFormed (n : ℕ) : ElementaryOp → Prop
  | .gate g => g.WellFormed n
  | .measure i => i < n

/-- Whether this instruction is a computational-basis measurement. -/
def ElementaryOp.isMeasurement : ElementaryOp → Bool
  | .gate _ => false
  | .measure _ => true

/-- Finite encoding of one gate or measurement. -/
def encElementaryOp : ElementaryOp ↪ List Bool :=
  (.trans
    (⟨fun
        | .gate g => Sum.inl g
        | .measure i => Sum.inr i,
      fun g h heq => by cases g <;> cases h <;> simp_all⟩ :
      ElementaryOp ↪ PaperGate ⊕ ℕ)
    (encSum encPaperGate encNat))

/-- An operation optionally conditioned on an earlier recorded measurement outcome.
D7 (L37) tests one earlier measurement for a specified bit. To test a conjunction of `k`
literals, copy each onto a fresh wire with a guarded X, AND the copies with Toffoli gates,
measure the result and use it in one guard. This takes `O(k)` gates. -/
abbrev QuantumStep := Option (ℕ × Bool) × ElementaryOp

/-- The finite encoding of a conditional or unconditional operation. -/
def encQuantumStep : QuantumStep ↪ List Bool :=
  encProd (encOption (encProd encNat encBool)) encElementaryOp

/-- An instruction is enabled when unconditional or when the earlier measurement was performed
and returned the required bit. The history has one slot per earlier instruction. -/
def QuantumStep.enabled (step : QuantumStep) (history : List (Option Bool)) : Bool :=
  match step.1 with
  | none => true
  | some (k, b) => history[k]? == some (some b)

/-- A circuit on a fixed register. Controls refer only to strictly earlier measurement instructions. -/
structure QuantumCircuit (n : ℕ) where
  steps : List QuantumStep
  valid_op : ∀ i : Fin steps.length, (steps[i]).2.WellFormed n
  valid_control : ∀ (i : Fin steps.length) (k : ℕ) (b : Bool),
    (steps[i]).1 = some (k, b) →
      ∃ hk : k < i.val, (steps[k]'(hk.trans i.isLt)).2.isMeasurement = true

namespace QuantumCircuit

variable {n : ℕ}

/-- The paper's size counts every qubit and every instruction. -/
def size (C : QuantumCircuit n) : ℕ :=
  n + C.steps.length

/-- The circuit encoding records its program. The wire count is supplied by the surrounding
register layout. -/
def enc : QuantumCircuit n ↪ List Bool :=
  (.trans ⟨QuantumCircuit.steps, fun C D h => by cases C; cases D; cases h; rfl⟩
    (encList encQuantumStep))

/-- A designated output is an unconditional computational-basis measurement (D7, L37).
Every run therefore has the specified output arity. -/
abbrev Output (C : QuantumCircuit n) :=
  {i : Fin C.steps.length // (C.steps[i]).1 = none ∧ (C.steps[i]).2.isMeasurement = true}

/-- Gate and measurement semantics inside a larger state, leaving the reference untouched. -/
noncomputable def runOp {R : Type*} [Fintype R] [DecidableEq R] (op : ElementaryOp)
    (valid : op.WellFormed n) (ρ : Density (QWord n × R)) :
    PMF (Option Bool × Density (QWord n × R)) :=
  match op with
  | .gate g => PMF.pure (none, ρ.applyUnitary (onFirst (g.matrix valid)))
  | .measure i => (ρ.measure (fun x => x.1 ⟨i, valid⟩)).map fun (b, state) => (some b, state)

/-- Run the circuit, retaining the full instruction-indexed history and the final quantum state.
Skipped instructions and gates leave an empty slot, which is never treated as a measurement. -/
noncomputable def run {R : Type*} [Fintype R] [DecidableEq R] (C : QuantumCircuit n)
    (ρ : Density (QWord n × R)) : PMF (List (Option Bool) × Density (QWord n × R)) :=
  (List.finRange C.steps.length).foldl (fun law i =>
    law.bind fun (history, state) =>
      let step := C.steps[i]
      if step.enabled history then
        (runOp step.2 (C.valid_op i) state).map fun (outcome, state') =>
          (history ++ [outcome], state')
      else PMF.pure (history ++ [none], state)) (PMF.pure ([], ρ))

/-- Read a designated measurement from the circuit history. Its slot is always populated in a run. -/
def Output.read {C : QuantumCircuit n} (out : C.Output) (history : List (Option Bool)) : Bool :=
  ((history[out.val.val]?).join).getD false

/-- The joint output law of an ordered set of designated measurements. -/
noncomputable def outputLaw (C : QuantumCircuit n) (outputs : List C.Output)
    (ρ : Density (QWord n)) : PMF (List Bool) :=
  (C.run (ρ.tensor (Density.basis ()))).map fun (history, _) =>
    outputs.map fun out => out.read history

end QuantumCircuit

/-- An adversary at one input length, with one designated output measurement and independent
quantum advice, which may be mixed. -/
structure QuantumTest where
  inputQubits : ℕ
  adviceQubits : ℕ
  workQubits : ℕ
  circuit : QuantumCircuit ((inputQubits + adviceQubits) + workQubits)
  advice : Density (QWord adviceQubits)
  output : circuit.Output

namespace QuantumTest

/-- The total size, including input, advice and work qubits and every operation. -/
def size (A : QuantumTest) : ℕ :=
  A.circuit.size

/-- A nonuniform family contains a separate circuit and advice state at each parameter. -/
abbrev Family := ℕ → QuantumTest

/-- Polynomial size of a family of advised circuits. -/
def PolynomialSize (A : Family) : Prop :=
  PolynomiallyBounded fun n => (A n).size

/-- Initialize the input register in its encoded basis state, tensor the independent advice, and
zero the work register. Fixed-length inputs agree with their supplied words. A shorter word is
padded with zeroes and a longer word is read through the input register's width. -/
noncomputable def initialState (A : QuantumTest) (w : List Bool) :
    Density (QWord ((A.inputQubits + A.adviceQubits) + A.workQubits)) :=
  let input := Density.basis (fun i : Fin A.inputQubits => w[i.val]?.getD false)
  let work := Density.basis (fun _ : Fin A.workQubits => false)
  (((input.tensor A.advice).reindex (splitWord _ _)).tensor work).reindex (splitWord _ _)

/-- Run the advised circuit on a classical word and return the designated measurement. -/
noncomputable def run (A : QuantumTest) (w : List Bool) : PMF Bool :=
  ((A.circuit.outputLaw [A.output] (A.initialState w))).map fun bits => bits.headD false

/-- The absolute difference of the two acceptance probabilities on the encoded input laws. -/
noncomputable def advantage (A : QuantumTest) (P P' : PMF (List Bool)) : ℝ≥0 :=
  Game.advantage (P.bind A.run) (P'.bind A.run)

end QuantumTest

end LevelledHE.P2
