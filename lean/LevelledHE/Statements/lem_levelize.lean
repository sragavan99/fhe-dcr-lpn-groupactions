module

public import LevelledHE.Defs.AppCircuit

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Circuits Cslib.Encoding LevelledHE Turing.MultiTapeTM

/-- `lem:levelize`, paper-v2 app_circuit.tex at f8b6d4a6. For `D ≥ 2`, a gadget circuit
with `m` inputs and depth at most `D - 1` has an equivalent circuit with `D` levels, `m` inputs
and at most `(gc(C) + m + 2)D` gates. Gadget depth is measured over paths to any gate, and the
two fixed constant wires are counted among the `m + 2` wires of the encoding. The resulting
circuit has one output wire at its top level by `LeveledCircuit.Computes`.

The uniform levelizer (L12′) takes `D` in unary and the encoded NAND circuit. The certificate
gives a time polynomial in the encoded input, which is polynomial in `D`, `m` and the gate count
on valid inputs. This form supplies the uniform generator used by `lem:dec-circuit`(b). -/
def lem_levelize : Prop :=
  ∃ levelize : ℕ × (Σ n, Circuit nandSignature n 1) → LeveledCircuit,
    ComputableInPolyTime levelize (encProd encUnary encNandCircuit) encLeveledCircuit ∧
    ∀ D m : ℕ, 2 ≤ D → ∀ C : NandCircuit m 1, C.depth ≤ D - 1 →
      (levelize (D, ⟨m + 2, C⟩)).levels = D ∧ (levelize (D, ⟨m + 2, C⟩)).inputs = m ∧
      (levelize (D, ⟨m + 2, C⟩)).size ≤ (C.size + m + 2) * D ∧
      (levelize (D, ⟨m + 2, C⟩)).Computes fun x => C.eval (fun i => x.getD i false) 0

end LevelledHE.Statements

end
