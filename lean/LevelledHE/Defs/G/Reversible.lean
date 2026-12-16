module

public import LevelledHE.Defs.G.Action
public import LevelledHE.Defs.P2.Implementations

/-! # The reversible circuits returned by the coherent action generator -/

@[expose] public section

namespace LevelledHE.G

open Cslib.Encoding Cslib.Quantum P2

/-- The three reversible gate codes of `def:g-action`, on zero-based wire indices. -/
inductive ReversibleGate where
  | flip (target : ℕ)
  | cnot (control target : ℕ)
  | toffoli (control₁ control₂ target : ℕ)
  deriving DecidableEq

namespace ReversibleGate

/-- Wire indices are in bounds and all wires of one gate are distinct. -/
def WellFormed (n : ℕ) : ReversibleGate → Prop
  | .flip t => t < n
  | .cnot s t => s < n ∧ t < n ∧ s ≠ t
  | .toffoli s u t => s < n ∧ u < n ∧ t < n ∧ s ≠ u ∧ s ≠ t ∧ u ≠ t

instance (g : ReversibleGate) (n : ℕ) : Decidable (g.WellFormed n) := by
  cases g <;> unfold WellFormed <;> infer_instance

/-- A gate acting on basis bits. Missing controls read zero and missing targets do nothing. -/
def apply {n : ℕ} (g : ReversibleGate) (w : QWord n) : QWord n :=
  let read (k : ℕ) := if h : k < n then w ⟨k, h⟩ else false
  let toggle (k : ℕ) (bit : Bool) : QWord n := fun i =>
    if i.val = k then w i ^^ bit else w i
  match g with
  | .flip t => toggle t true
  | .cnot s t => toggle t (read s)
  | .toffoli s u t => toggle t (read s && read u)

/-- Encoding of NOT, CNOT and Toffoli commands. -/
def enc : ReversibleGate ↪ List Bool :=
  (⟨fun
    | .flip t => Sum.inl t
    | .cnot s t => Sum.inr (Sum.inl (s, t))
    | .toffoli s u t => Sum.inr (Sum.inr (s, u, t)),
    by intro a b h; cases a <;> cases b <;> simp_all⟩ :
      ReversibleGate ↪ ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))).trans
    (encSum encNat (encSum (encProd encNat encNat) (encProd encNat (encProd encNat encNat))))

/-- Exact gate decompositions in chronological order, with inverse T expanded as seven T
operations. The Toffoli decomposition is the one cited in g_setup.tex. -/
def expand : ReversibleGate → List PaperGate
  | .flip t => [.h t] ++ List.replicate 4 (.t t) ++ [.h t]
  | .cnot s t => [.cnot s t]
  | .toffoli s u t =>
      [.h t, .cnot u t] ++ List.replicate 7 (.t t) ++
      [.cnot s t, .t t, .cnot u t] ++ List.replicate 7 (.t t) ++
      [.cnot s t, .t u, .t t, .h t, .cnot s u, .t s] ++ List.replicate 7 (.t u) ++
      [.cnot s u]

/-- The expansion preserves the wire bounds and distinctness needed by the gate syntax. -/
theorem expand_wellFormed {n : ℕ} {src : ReversibleGate} (h : src.WellFormed n)
    {g : PaperGate} (hg : g ∈ src.expand) : g.WellFormed n := by
  cases src <;> simp [WellFormed, expand] at h hg <;>
    grind [PaperGate.WellFormed]

end ReversibleGate

/-- The gate list returned by `Coh`, measured against the fixed three data-register widths
and the declared number of work bits. -/
structure ReversibleCircuit where
  workBits : ℕ
  gates : List ReversibleGate
  deriving DecidableEq

namespace ReversibleCircuit

/-- The machine-facing description of a reversible circuit. -/
def enc : ReversibleCircuit ↪ List Bool :=
  (⟨fun c => (c.workBits, c.gates), by
    intro a b h
    cases a
    cases b
    simpa using h⟩ : ReversibleCircuit ↪ ℕ × List ReversibleGate).trans
    (encProd Turing.MultiTapeTM.encUnary (encList ReversibleGate.enc))

/-- A circuit of `n` data wires and its declared work wires is well-formed. -/
def WellFormed (c : ReversibleCircuit) (n : ℕ) : Prop :=
  ∀ gate ∈ c.gates, gate.WellFormed (n + c.workBits)

instance (c : ReversibleCircuit) (n : ℕ) : Decidable (c.WellFormed n) := by
  unfold WellFormed
  infer_instance

/-- Run the reversible gate list on classical bits in chronological order. -/
def run {n : ℕ} (c : ReversibleCircuit) (w : QWord (n + c.workBits)) : QWord (n + c.workBits) :=
  c.gates.foldl (fun state gate => gate.apply state) w

/-- The contiguous actor, input point, target and work registers, with fresh zero work bits. -/
def initial (c : ReversibleCircuit) {b p : ℕ} (actor : QWord b) (point target : QWord p) :
    QWord (b + p + p + c.workBits) :=
  (splitWord (b + p + p) c.workBits).symm
    ((P2.coherentBasisEquiv b p).symm (actor, point, target), fun _ => false)

/-- A good circuit works on all valid inputs simultaneously, for every target, and restores
its work bits to zero. -/
def GoodFor {b : ℕ} (c : ReversibleCircuit) (D : GroupAction b) : Prop :=
  ∀ (g : D.Group) (x : D.Point) (w : P2.QWord D.pointBits),
    c.run (c.initial (D.groupEncoding g) (D.pointEncoding x) w) =
      c.initial (D.groupEncoding g) (D.pointEncoding x)
        (fun i => w i ^^ D.pointEncoding (D.act g x) i)

/-- Execute `Coh` on classical bits with zero target and work registers and return the target.
The raw actor and point words are read at the indicated public widths. -/
def readTarget (c : ReversibleCircuit) (b p : ℕ) (actor point : List Bool) : List Bool :=
  let initial := c.initial (fun i : Fin b => actor[i.val]?.getD false)
    (fun i : Fin p => point[i.val]?.getD false) (fun _ => false)
  let data := (splitWord (b + p + p) c.workBits (c.run initial)).1
  List.ofFn ((coherentBasisEquiv b p data).2.2)

/-- The expanded gate codes, each with the wire bounds required by the quantum circuit. -/
def paperGates {n : ℕ} (c : ReversibleCircuit) (valid : c.WellFormed n) :
    List {g : PaperGate // g.WellFormed (n + c.workBits)} :=
  c.gates.attach.flatMap fun gate =>
    gate.val.expand.attach.map fun expanded =>
      ⟨expanded.val, ReversibleGate.expand_wellFormed (valid gate.val gate.property)
        expanded.property⟩

/-- Replace the reversible gates by their exact gate-set decompositions. -/
def quantumCircuit {n : ℕ} (c : ReversibleCircuit) (valid : c.WellFormed n) :
    QuantumCircuit (n + c.workBits) where
  steps := (c.paperGates valid).map fun g => (none, .gate g.val)
  valid_op := by
    intro i
    change (((c.paperGates valid).map fun g => (none, ElementaryOp.gate g.val))[i.val]'i.isLt).2.WellFormed _
    simp only [List.getElem_map, ElementaryOp.WellFormed]
    exact ((c.paperGates valid)[i.val]'(by simpa using i.isLt)).property
  valid_control := by
    intro i k b h
    simp at h

/-- The matrix of that same gate sequence. The last chronological gate multiplies on the left. -/
noncomputable def unitary {n : ℕ} (c : ReversibleCircuit) (valid : c.WellFormed n) :
    Gate (n + c.workBits) :=
  (c.paperGates valid).foldl (fun U g => g.val.matrix g.property * U) 1

/-- The implementation retains the full three-register input, discards work, and measures
nothing inside the reversible circuit. -/
def implementation {n : ℕ} (c : ReversibleCircuit) (valid : c.WellFormed n) :
    CircuitImplementation n n 0 where
  ancillas := c.workBits
  circuit := c.quantumCircuit valid
  kept := Function.Embedding.refl _
  measured := ⟨Fin.elim0, fun a => a.elim0⟩

end ReversibleCircuit
end LevelledHE.G
