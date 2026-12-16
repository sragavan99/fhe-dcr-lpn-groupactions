module

public import LevelledHE.Lib.Arith.Multiplier
public import LevelledHE.Lib.Arith.Encoding
public import LevelledHE.Statements.lem_adder
public import LevelledHE.Statements.lem_multiplier

/-! Uniform polynomial-time generation of the multiplier from the adder generator. -/

@[expose] public section

namespace LevelledHE.Lib.Arith

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

private abbrev RowIndex := Σ u : ℕ, Fin u

private abbrev encRowIndex : RowIndex ↪ List Bool := Circuit.encWithFinUnary encUnary id

private abbrev BitIndex := Σ r : RowIndex, Fin r.1

private abbrev encBitIndex : BitIndex ↪ List Bool := Circuit.encWithFinUnary encRowIndex Sigma.fst

private theorem bit_row_parameter : ComputableInPolyTime (fun q : BitIndex => q.1)
    encBitIndex encRowIndex := fin_parameter encRowIndex Sigma.fst

private theorem bit_row_width : ComputableInPolyTime (fun q : BitIndex => q.1.1)
    encBitIndex encUnary := (fin_parameter encUnary id).comp bit_row_parameter

private theorem bit_row_index : ComputableInPolyTime (fun q : BitIndex => q.1.2.val)
    encBitIndex encUnary := (fin_index_unary encUnary id).comp bit_row_parameter

private theorem bit_column_index : ComputableInPolyTime (fun q : BitIndex => q.2.val)
    encBitIndex encUnary := fin_index_unary encRowIndex Sigma.fst

private theorem row_bit_inputs_code :
    HasNandCode (fun q : BitIndex => Circuit.wiring nandSignature (rowBitInputs q.1.2 q.2))
      encBitIndex := by
  apply Circuit.computableInPolyTime_code_wiring (hm := const 2)
  have hp := fin_parameter encBitIndex (fun _ => 2)
  have hj := fin_index_unary encBitIndex (fun _ => 2)
  have hleft := bit_row_index.comp hp
  have hright := (unary_add' bit_row_width (unary_sub' bit_column_index bit_row_index)).comp hp
  have h := (unary_lt' hj (const 1)).ite hleft hright
  apply unary_to_binary.comp (h.of_enc_eq ?_)
  rintro ⟨q, j⟩
  fin_cases j <;> rfl

private theorem zero_row_bit_code :
    HasNandCode
      (fun q : BitIndex => Circuit.wiring nandSignature (outputCount := 1)
        (fun _ => constWire (q.1.1 + q.1.1) false))
      encBitIndex := by
  apply Circuit.computableInPolyTime_code_wiring (hm := const 1)
  have h := (unary_add' bit_row_width bit_row_width).comp (fin_parameter encBitIndex (fun _ => 1))
  exact unary_to_binary.comp h

private theorem row_bit_code : HasNandCode (fun q : BitIndex => rowBit q.1.2 q.2) encBitIndex := by
  unfold rowBit
  refine Circuit.computableInPolyTime_code_ite (unary_le' bit_row_index bit_column_index) ?_
    zero_row_bit_code
  exact Circuit.computableInPolyTime_code_comp
    (unary_to_binary.comp (double_arity_polytime.comp bit_row_width))
    (const andGate.code) row_bit_inputs_code

private theorem product_row_code : HasNandCode (fun q : RowIndex => productRow q.2) encRowIndex := by
  have hu := fin_parameter encUnary id
  have hn := unary_to_binary.comp (double_arity_polytime.comp hu)
  unfold productRow
  exact Circuit.computableInPolyTime_code_append hn
    (Circuit.computableInPolyTime_code_pi hn hu row_bit_code)
    (suffix_wiring_code (unary_add' hu hu) (const 2))

private theorem multiplier_code {A : (u : ℕ) → NandCircuit (u + u) (u + 1)}
    (hA : HasNandCode A encUnary) :
    HasNandCode (fun u => multiplier (A u)) encUnary := by
  have hn := unary_to_binary.comp double_arity_polytime
  unfold multiplier
  apply Circuit.computableInPolyTime_code_comp hn (prefix_wiring_code id')
  refine Circuit.computableInPolyTime_code_balanced hn (padded_add_code hA)
    (padded_zero_code (unary_add' id' id') id') ?_
  simpa only [List.map_map, Function.comp_def, List.ofFn_eq_map] using
    Circuit.computableInPolyTime_ofFn_unary id' product_row_code

/-- The polynomial-time adder supplies all the inner circuits of the multiplier. -/
theorem multiplier_of_adder (h : Statements.lem_adder) : Statements.lem_multiplier := by
  obtain ⟨⟨A, hA, hspec⟩, _⟩ := h
  refine ⟨fun u => multiplier (A u), ?_, ?_⟩
  · exact nand_multi_polytime_of_code double_arity_polytime id'
      (multiplier_code (nand_multi_code_of_polytime hA))
  · intro u hu
    obtain ⟨hs, hd, he⟩ := hspec u (by omega)
    exact ⟨multiplier_size_le (A u) hu hs, multiplier_depth_le (A u) hd,
      fun a b ha _ => multiplier_eval (A u) he a b ha⟩

end LevelledHE.Lib.Arith

end
