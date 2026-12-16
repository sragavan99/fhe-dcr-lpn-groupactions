module

public import LevelledHE.Lib.DecCircuit.Composition
public import CslibFrontier.Computability.Circuit.Balanced

/-! Fan-out by wiring and balanced composition with bounds on all gates. -/

@[expose] public section

namespace LevelledHE.Lib.Arith

open Cslib.Circuits
open LevelledHE.Lib.DecCircuit (program_depth_comp_le program_depth_parallel_le
  program_depth_pi_le)

variable {σ : Signature} {n m r : ℕ}

/-- A wiring circuit has no internal gates. -/
@[simp] theorem program_depth_wiring (select : Fin m → Fin n) :
    (Circuit.wiring σ select).program.depth = 0 := rfl

/-- Combining the leaves in a balanced tree adds at most one operator depth per level.
The bound includes unused gates in the operator and leaves. -/
theorem program_depth_balanced_le (op : Circuit σ (r + r) r) (unit : Circuit σ n r)
    {leaves : List (Circuit σ n r)} {d : ℕ}
    (hleaves : ∀ C ∈ leaves, C.program.depth ≤ d)
    (hunit : leaves = [] → unit.program.depth ≤ d) :
    (Circuit.balanced op unit leaves).program.depth ≤
      d + op.program.depth * Nat.clog 2 leaves.length := by
  refine List.apply_balancedFold_le (fun c : Circuit σ n r => c.program.depth) ?_ hleaves hunit
  intro c e
  exact (program_depth_comp_le op (c.append e)).trans <|
    (Nat.add_le_add_left (program_depth_parallel_le c e) _).trans_eq (Nat.add_comm _ _)

/-- A single NAND gate; it can be fed by arbitrary selected wires. -/
def nandGate (left right : Fin n) : Circuit nandSignature n 1 :=
  Circuit.oneGate .nand ![left, right]

@[simp] theorem nand_gate_eval (left right : Fin n) (x : Fin n → Bool) :
    (nandGate left right).eval nandInterpretation x 0 = !(x left && x right) := rfl

@[simp] theorem nand_gate_size (left right : Fin n) : (nandGate left right).size = 1 := rfl

@[simp] theorem nand_gate_program_depth (left right : Fin n) :
    (nandGate left right).program.depth = 1 := rfl

/-- The two-gate AND gadget. -/
def andGate : Circuit nandSignature 2 1 :=
  (nandGate 0 0).comp (nandGate 0 1)

@[simp] theorem and_gate_eval (x : Fin 2 → Bool) :
    andGate.eval nandInterpretation x 0 = (x 0 && x 1) := by
  simp only [andGate, Circuit.eval_comp, nand_gate_eval, Bool.and_self, Bool.not_not]

@[simp] theorem and_gate_size : andGate.size = 2 := rfl

@[simp] theorem and_gate_program_depth : andGate.program.depth = 2 := by decide

/-- The four-gate XOR gadget with the first NAND feeding both middle gates. -/
def xorGate : Circuit nandSignature 2 1 where
  program := (((Program.empty.gate ⟨NandOp.nand, ![.input 0, .input 1]⟩).gate
    ⟨NandOp.nand, ![.input 0, .gate 0]⟩).gate ⟨NandOp.nand, ![.input 1, .gate 0]⟩).gate
    ⟨NandOp.nand, ![.gate 1, .gate 2]⟩
  outputs := ![.gate 3]

@[simp] theorem xor_gate_eval (x : Fin 2 → Bool) :
    xorGate.eval nandInterpretation x 0 = (x 0 ^^ x 1) := by
  change (!(!(x 0 && !(x 0 && x 1)) && !(x 1 && !(x 0 && x 1)))) = _
  cases x 0 <;> cases x 1 <;> rfl

@[simp] theorem xor_gate_size : xorGate.size = 4 := rfl

@[simp] theorem xor_gate_program_depth : xorGate.program.depth = 3 := by decide

/-- Run one copy of a binary gate gadget for every selected pair of wires. -/
def gateLayer (gate : Circuit nandSignature 2 1) (sel : Fin m → Fin 2 → Fin n) :
    Circuit nandSignature n m :=
  Circuit.pi fun i => gate.comp (Circuit.wiring nandSignature (sel i))

@[simp] theorem gate_layer_size (gate : Circuit nandSignature 2 1)
    (sel : Fin m → Fin 2 → Fin n) :
    (gateLayer gate sel).size = m * gate.size := by
  simp [gateLayer]

theorem gate_layer_program_depth_le (gate : Circuit nandSignature 2 1)
    (sel : Fin m → Fin 2 → Fin n) :
    (gateLayer gate sel).program.depth ≤ gate.program.depth := by
  apply program_depth_pi_le
  intro i
  simpa only [program_depth_wiring, Nat.add_zero] using
    program_depth_comp_le gate (Circuit.wiring nandSignature (sel i))

@[simp] theorem gate_layer_eval (gate : Circuit nandSignature 2 1)
    (sel : Fin m → Fin 2 → Fin n) (x : Fin n → Bool) (i : Fin m) :
    (gateLayer gate sel).eval nandInterpretation x i =
      gate.eval nandInterpretation (x ∘ sel i) 0 := by
  simp [gateLayer, Circuit.eval_comp]

end LevelledHE.Lib.Arith

end
