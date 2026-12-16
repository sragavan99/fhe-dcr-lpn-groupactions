module

public import LevelledHE.Lib.Arith.Comparison
public import LevelledHE.Lib.Arith.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! Polynomial-time enumeration of the adder's three circuit stages and comparator wiring. -/

@[expose] public section

namespace LevelledHE.Lib.Arith

open Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {n m : α → ℕ}

/-- The code of two selected input wires is computed from their unary positions. -/
private theorem two_wiring_code {left right : (a : α) → Fin (n a)}
    (hl : ComputableInPolyTime (fun a => (left a).val) enc encUnary)
    (hr : ComputableInPolyTime (fun a => (right a).val) enc encUnary) :
    HasNandCode (fun a => Circuit.wiring nandSignature ![left a, right a]) enc := by
  apply Circuit.computableInPolyTime_code_wiring (hm := const 2)
  have hp := fin_parameter enc (fun _ => 2)
  have hj := fin_index_unary enc (fun _ => 2)
  have h := (unary_lt' hj (const 1)).ite (hl.comp hp) (hr.comp hp)
  apply unary_to_binary.comp (h.of_enc_eq ?_)
  rintro ⟨a, j⟩
  fin_cases j <;> rfl

private theorem gate_layer_code (gate : Circuit nandSignature 2 1)
    {sel : (a : α) → Fin (m a) → Fin 2 → Fin (n a)}
    (hn : ComputableInPolyTime n enc encNat) (hm : ComputableInPolyTime m enc encUnary)
    (hsel : HasNandCode
      (fun q : Σ a, Fin (m a) => Circuit.wiring nandSignature (sel q.1 q.2))
      (Circuit.encWithFinUnary enc m)) :
    HasNandCode (fun a => gateLayer gate (sel a)) enc := by
  unfold gateLayer
  exact Circuit.computableInPolyTime_code_pi hn hm
    (Circuit.computableInPolyTime_code_comp (hn.comp (fin_parameter enc m))
      (const gate.code) hsel)

private abbrev Position := Σ u : ℕ, Fin u

private abbrev encPosition : Position ↪ List Bool := Circuit.encWithFinUnary encUnary id

private theorem add_bit_inputs_code :
    HasNandCode (fun q : Position => Circuit.wiring nandSignature (addBitInputs q.2))
      encPosition := by
  unfold addBitInputs
  have hu := fin_parameter encUnary id
  have hi := fin_index_unary encUnary id
  exact two_wiring_code hi (unary_add' hu hi)

private theorem generate_propagate_code :
    HasNandCode generatePropagate encUnary := by
  have hn := unary_to_binary.comp double_arity_polytime
  unfold generatePropagate
  exact Circuit.computableInPolyTime_code_append hn
    (Circuit.computableInPolyTime_code_append hn
      (gate_layer_code xorGate hn id' add_bit_inputs_code)
      (gate_layer_code andGate hn id' add_bit_inputs_code))
    (suffix_wiring_code (unary_add' id' id') (const 2))

private theorem carry_unit_code : HasNandCode carryUnit encUnary :=
  suffix_wiring_code (unary_add' id' id') (const 2)

private theorem carry_leaf_code :
    HasNandCode (fun q : Position => carryLeaf q.2) encPosition := by
  unfold carryLeaf
  have hu := fin_parameter encUnary id
  have hi := fin_index_unary encUnary id
  exact two_wiring_code (unary_add' hu hi) hi

private abbrev Prefix := Σ u : ℕ, Fin (u + 1)

private abbrev encPrefix : Prefix ↪ List Bool := Circuit.encWithFinUnary encUnary (fun u => u + 1)

private theorem carry_circuit_code :
    HasNandCode (fun q : Prefix => carryCircuit q.2) encPrefix := by
  have hu := fin_parameter encUnary (fun u => u + 1)
  have hj := fin_index_unary encUnary (fun u => u + 1)
  have hn := unary_to_binary.comp (double_arity_polytime.comp hu)
  have hall := (Circuit.computableInPolyTime_ofFn_unary
    (f := fun _ i => (carryLeaf i).code) (encB := encNandCode) id' carry_leaf_code).comp hu
  have hleaves : ComputableInPolyTime
      (fun q : Prefix => (((List.finRange q.1).take q.2.val).map carryLeaf).map Circuit.code)
      encPrefix (encList encNandCode) := by
    simpa only [List.map_map, Function.comp_def, List.ofFn_eq_map, List.map_take] using
      listTakeWithInput hall hj
  unfold carryCircuit
  exact Circuit.computableInPolyTime_code_comp hn
    (const (Circuit.wiring nandSignature (fun _ : Fin 1 => (0 : Fin 2))).code)
    (Circuit.computableInPolyTime_code_balanced hn (const carryMerge.code)
      (carry_unit_code.comp hu) hleaves)

private theorem propagate_wiring_code :
    HasNandCode (fun u : ℕ => Circuit.wiring nandSignature (Fin.castAdd 2 ∘ (Fin.castAdd u : Fin u → Fin (u + u))))
      encUnary := by
  exact Circuit.computableInPolyTime_code_wiring (hm := id')
    (unary_to_binary.comp (fin_index_unary encUnary id))

private theorem carry_stage_code : HasNandCode carryStage encUnary := by
  have hn := unary_to_binary.comp double_arity_polytime
  unfold carryStage
  exact Circuit.computableInPolyTime_code_append hn propagate_wiring_code
    (Circuit.computableInPolyTime_code_pi hn (unary_add' id' (const 1)) carry_circuit_code)

private theorem sum_bit_inputs_code :
    HasNandCode (fun q : Position => Circuit.wiring nandSignature (sumBitInputs q.2))
      encPosition := by
  unfold sumBitInputs
  have hu := fin_parameter encUnary id
  have hi := fin_index_unary encUnary id
  exact two_wiring_code hi (unary_add' hu hi)

private theorem final_carry_wiring_code :
    HasNandCode (fun u : ℕ => Circuit.wiring nandSignature (fun _ : Fin 1 => Fin.natAdd u (Fin.last u)))
      encUnary := by
  apply Circuit.computableInPolyTime_code_wiring (hm := const 1)
  have hu := fin_parameter encUnary (fun _ => 1)
  exact unary_to_binary.comp (unary_add' hu hu)

private theorem sum_stage_code : HasNandCode sumStage encUnary := by
  have hn := unary_to_binary.comp (unary_add' id' (unary_add' id' (const 1)))
  unfold sumStage
  exact Circuit.computableInPolyTime_code_append hn
    (gate_layer_code xorGate hn id' sum_bit_inputs_code) final_carry_wiring_code

theorem adder_code : HasNandCode adder encUnary := by
  have hn := unary_to_binary.comp double_arity_polytime
  unfold adder
  exact Circuit.computableInPolyTime_code_comp hn sum_stage_code
    (Circuit.computableInPolyTime_code_comp hn carry_stage_code generate_propagate_code)

/-- A single polynomial-time machine emits the full carry-lookahead circuit for every width. -/
theorem adder_polytime :
    ComputableInPolyTime
      (fun u => (⟨u + 1, u + u + 2, adder u⟩ : Σ k, Σ n, Circuit nandSignature n k))
      encUnary encNandCircuitMulti :=
  nand_multi_polytime_of_code double_arity_polytime (unary_add' id' (const 1)) adder_code

private abbrev encComparison : ℕ × ℕ ↪ List Bool := encProd encUnary encNat

private theorem comparison_width :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encComparison encUnary :=
  fst encUnary encNat

private theorem comparison_inputs_val (p : ℕ × ℕ) (j : Fin (p.1 + p.1 + 2)) :
    (comparisonInputs p j).val =
      if j.val < p.1 then j.val else
        if j.val < p.1 + p.1 then
          p.1 + ((2 ^ p.1 - p.2).testBit (j.val - p.1)).toNat
        else j.val - p.1 := by
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j =>
      simp [comparisonInputs, j.isLt]
    | right j =>
      have h₁ : ¬ p.1 + j.val < p.1 := by omega
      have h₂ : p.1 + j.val < p.1 + p.1 := by omega
      simp only [comparisonInputs, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd,
        h₁, h₂, ite_false, ite_true, Nat.add_sub_cancel_left, constWire]
      cases (2 ^ p.1 - p.2).testBit j <;> rfl
  | right j =>
    have h₁ : ¬ p.1 + p.1 + j.val < p.1 := by omega
    have h₂ : ¬ p.1 + p.1 + j.val < p.1 + p.1 := by omega
    simp only [comparisonInputs, Fin.addCases_right, Fin.val_natAdd, h₁, h₂, ite_false]
    omega

private theorem comparison_inputs_code :
    HasNandCode (fun p => Circuit.wiring nandSignature (comparisonInputs p)) encComparison := by
  apply Circuit.computableInPolyTime_code_wiring (double_arity_polytime.comp comparison_width)
  have hp := fin_parameter encComparison (fun p => p.1 + p.1 + 2)
  have hj := fin_index_unary encComparison (fun p => p.1 + p.1 + 2)
  have hu := comparison_width.comp hp
  have ht := (snd encUnary encNat).comp hp
  have hoff := unary_sub' hj hu
  have hc := binary_sub' (binary_pow' (const 2) hu) ht
  have hbit := bool_toUnary.comp (binary_testBit hc hoff)
  have h := (unary_lt' hj hu).ite hj
    ((unary_lt' hj (unary_add' hu hu)).ite (unary_add' hu hbit) hoff)
  apply unary_to_binary.comp (h.of_enc_eq ?_)
  intro q
  rw [comparison_inputs_val]
  simp only [decide_eq_true_eq]
  rfl

private theorem comparison_output_code :
    HasNandCode
      (fun p : ℕ × ℕ => Circuit.wiring nandSignature (fun _ : Fin 1 => Fin.last p.1))
      encComparison := by
  apply Circuit.computableInPolyTime_code_wiring (hm := const 1)
  exact unary_to_binary.comp (comparison_width.comp (fin_parameter encComparison (fun _ => 1)))

private theorem comparator_code : HasNandCode comparator encComparison := by
  have hn := unary_to_binary.comp (unary_add' comparison_width (const 2))
  unfold comparator
  exact Circuit.computableInPolyTime_code_comp hn comparison_output_code
    (Circuit.computableInPolyTime_code_comp hn (adder_code.comp comparison_width)
      comparison_inputs_code)

/-- Computing the public bits and the substituted circuit is polynomial-time on the pair input. -/
theorem comparator_polytime :
    ComputableInPolyTime
      (fun p => (⟨p.1 + 2, comparator p⟩ : Σ n, Circuit nandSignature n 1))
      (encProd encUnary encNat) encNandCircuit :=
  nand_single_polytime_of_code (unary_add' comparison_width (const 2)) comparator_code

end LevelledHE.Lib.Arith

end
