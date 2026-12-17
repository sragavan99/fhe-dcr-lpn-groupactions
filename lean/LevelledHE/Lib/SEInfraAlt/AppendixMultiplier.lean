module

public import LevelledHE.Defs.SE.AppCircuit
public import LevelledHE.Lib.Arith.AdderTime
public import LevelledHE.Lib.Decoder.ConstructionTime

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open Arith

private abbrev Row := Σ w : ℕ, Fin w
private abbrev Column := Σ r : Row, Fin r.1
private abbrev encRow := Circuit.encWithFinUnary encUnary id
private abbrev encColumn := Circuit.encWithFinUnary encRow Sigma.fst

private theorem rowWidth : ComputableInPolyTime (fun r : Row => r.1) encRow encUnary :=
  fin_parameter encUnary id

private theorem columnCode : HasNandCode (fun p : Column => rowBit p.1.2 p.2) encColumn := by
  have row := fin_parameter encRow Sigma.fst
  have w := rowWidth.comp row
  have i := (fin_index_unary encUnary id).comp row
  have j := fin_index_unary encRow Sigma.fst
  have arity := (unary_to_binary.comp double_arity_polytime).comp w
  have wiringCode : HasNandCode
      (fun p : Column => Circuit.wiring nandSignature (rowBitInputs p.1.2 p.2)) encColumn := by
    apply Circuit.computableInPolyTime_code_wiring (hm := const 2)
    let pick := fin_index_unary encColumn (fun _ => 2)
    let col := fin_parameter encColumn (fun _ => 2)
    have h := (Arith.unary_lt' pick (const 1)).ite (i.comp col) ((unary_add' w (unary_sub' j i)).comp col)
    apply unary_to_binary.comp (h.of_enc_eq ?_)
    rintro ⟨p, k⟩
    fin_cases k <;> rfl
  have zeroCode : HasNandCode
      (fun p : Column => Circuit.wiring nandSignature
        (fun _ : Fin 1 => constWire (p.1.1 + p.1.1) false)) encColumn := by
    apply Circuit.computableInPolyTime_code_wiring (hm := const 1)
    exact unary_to_binary.comp ((unary_add' w w).comp (fin_parameter encColumn (fun _ => 1)))
  unfold rowBit
  exact Circuit.computableInPolyTime_code_ite (Arith.unary_le' i j)
    (Circuit.computableInPolyTime_code_comp arity (const andGate.code) wiringCode) zeroCode

private theorem rowCode : HasNandCode (fun r : Row => productRow r.2) encRow := by
  have arity := (unary_to_binary.comp double_arity_polytime).comp rowWidth
  unfold productRow
  exact Circuit.computableInPolyTime_code_append arity
    (Circuit.computableInPolyTime_code_pi arity rowWidth columnCode)
    (suffix_wiring_code (unary_add' rowWidth rowWidth) (const 2))

/-- Concrete-witness version of Part I's `Arith.multiplier_of_adder` time certificate.
The generated circuit is the existing multiplier specialized to the concrete adder. -/
theorem appendixMultiplier_polyTime :
    ComputableInPolyTime
      (fun w => (⟨w, w + w + 2, multiplier (adder w)⟩ : Σ k, Σ n, Circuit nandSignature n k))
      encUnary encNandCircuitMulti := by
  apply nand_multi_polytime_of_code double_arity_polytime id'
  have arity := unary_to_binary.comp double_arity_polytime
  have hadd := padded_add_code (nand_multi_code_of_polytime adder_polytime)
  unfold multiplier
  apply Circuit.computableInPolyTime_code_comp arity (prefix_wiring_code id')
  refine Circuit.computableInPolyTime_code_balanced arity hadd
    (padded_zero_code (unary_add' id' id') id') ?_
  simpa only [List.map_map, Function.comp_def, List.ofFn_eq_map] using
    Circuit.computableInPolyTime_ofFn_unary id' rowCode

/-- Part I's `Decoder.decoder_polytime` on the exact Appendix B decoder used by both
SE lane generators. The code generation certificate applies to the complete typed input. -/
theorem appendixDecoder_polyTime :
    ComputableInPolyTime
      (fun p => (⟨4 * p.1 + 2, SE.appendixDecoder p⟩ : Σ n, Circuit nandSignature n 1))
      encDecoderInput encNandCircuit :=
  Decoder.decoder_polytime adder_polytime comparator_polytime appendixMultiplier_polyTime

end LevelledHE.Lib.SEInfraAlt

end
