module

public import LevelledHE.Lib.SELevelled.Nodes

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits
open LevelledHE.SE

variable {m : ℕ} (C : SchemeCircuit m)

theorem operand_length_le (w : Wire m C.size) (k : ℕ) :
    (SE.operandWires C w k).length ≤ 2 := by
  cases w with
  | input i => simp [SE.operandWires]
  | gate g =>
    by_cases h : SE.layerOf C (.gate g) = k
    · rw [SE.operandWires, ite_eq_left h]
      simp only [SE.gateOperands, List.length_map, List.length_finRange]
      cases (C.program.lines g).op <;> decide +revert
    · simp only [SE.operandWires, ite_eq_right h, List.length_cons, List.length_nil]
      decide

/-- At a positive layer an original gate is NAND or identity, and a padding node is identity. -/
theorem operand_arity {L k : ℕ} {w : Wire m C.size}
    (hw : SE.isNode C L w (k + 1) = true) :
    (SE.operandWires C w (k + 1)).length =
      (match SE.nodeType C w (k + 1) with | .nand => 2 | .ident => 1) := by
  cases w with
  | input i => rfl
  | gate g =>
    by_cases hown : SE.layerOf C (.gate g) = k + 1
    · rcases hop : (C.program.lines g).op with _ | _ | b
      · simp only [SE.operandWires, SE.nodeType, hop, hown, ite_true, SE.gateOperands,
          List.length_map, List.length_finRange]
      · simp only [SE.operandWires, SE.nodeType, hop, hown, ite_true, SE.gateOperands,
          List.length_map, List.length_finRange]
      · have hz := layer_const C hop
        omega
    · cases hop : (C.program.lines g).op <;>
        simp only [SE.operandWires, hown, SE.nodeType, hop, ite_false, List.length_cons, List.length_nil,
          Nat.zero_add, show ¬ k + 1 = SE.layerOf C (.gate g) from Ne.symm hown]

/-- The clear value of a positive-layer node is the operation on its preceding-layer operands,
including when the node is padding for a constant or an input. -/
theorem wireValue_node (μ : Fin m → Bool) {L k : ℕ} {w : Wire m C.size}
    (hw : SE.isNode C L w (k + 1) = true) :
    let bits := (SE.operandWires C w (k + 1)).map (SE.wireValue C μ)
    (match SE.nodeType C w (k + 1) with
    | .nand => !(bits.getD 0 false && bits.getD 1 false)
    | .ident => bits.getD 0 false) = SE.wireValue C μ w := by
  cases w with
  | input i => rfl
  | gate g =>
    by_cases hown : SE.layerOf C (.gate g) = k + 1
    · have hval := (C.program.lines_eval SE.schemeInterpretation μ g).symm
      change SE.wireValue C μ (.gate g) =
        SE.schemeInterpretation (C.program.lines g).op
          (SE.wireValue C μ ∘ (C.program.lines g).wires) at hval
      simp only [SE.operandWires, ite_eq_left hown, SE.gateOperands, SE.nodeType, ite_eq_left hown.symm]
      generalize he : C.program.lines g = line at hval ⊢
      rcases line with ⟨op, wires⟩
      cases op with
      | nand => exact hval.symm
      | ident => exact hval.symm
      | const bit =>
        have hz := layer_const C (congrArg Line.op he)
        omega
    · cases hop : (C.program.lines g).op <;>
        simp only [SE.operandWires, hown, SE.nodeType, hop, ite_false, List.map_cons, List.map_nil,
          List.getD_cons_zero, show ¬ k + 1 = SE.layerOf C (.gate g) from Ne.symm hown]

end LevelledHE.Lib.SELevelled

end
