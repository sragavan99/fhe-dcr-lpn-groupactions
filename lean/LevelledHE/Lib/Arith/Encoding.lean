module

public import LevelledHE.Lib.Arith.SumTree
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Polynomial-time code operations and their framing in the frozen encodings. -/

@[expose] public section

namespace LevelledHE.Lib.Arith

open Cslib Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

/-- Unframed gate and output lists for a NAND circuit. -/
abbrev NandCode := List (NandOp × List ℕ) × List ℕ

/-- The encoding of the pair of gate and output lists. -/
abbrev encNandCode : NandCode ↪ List Bool := Circuit.encCode encNandOp

variable {α : Type} {enc : α ↪ List Bool} {n k : α → ℕ}

/-- The common circuit-code certificate on dependent families. -/
abbrev HasNandCode (C : (a : α) → Circuit nandSignature (n a) (k a)) (enc : α ↪ List Bool) :
    Prop :=
  ComputableInPolyTime (fun a => (C a).code) enc encNandCode

/-- Read a multi-output circuit's raw code from its explicitly framed encoding. -/
theorem nand_multi_code_of_polytime {C : (a : α) → Circuit nandSignature (n a) (k a)}
    (h : ComputableInPolyTime
      (fun a => (⟨k a, n a, C a⟩ : Σ k, Σ n, Circuit nandSignature n k)) enc encNandCircuitMulti) :
    HasNandCode C enc := by
  have hframe : ComputableInPolyTime
      (fun c : Σ k, Σ n, Circuit nandSignature n k => (c.1, c.2.1, c.2.2.code))
      encNandCircuitMulti (encProd encUnary (encProd encUnary encNandCode)) :=
    of_eq fun _ => rfl
  exact (snd encUnary encNandCode).comp ((snd encUnary _).comp (hframe.comp h))

/-- Frame the code of a multi-output circuit with unary output and input arities. -/
theorem nand_multi_polytime_of_code {C : (a : α) → Circuit nandSignature (n a) (k a)}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hc : HasNandCode C enc) :
    ComputableInPolyTime
      (fun a => (⟨k a, n a, C a⟩ : Σ k, Σ n, Circuit nandSignature n k)) enc encNandCircuitMulti :=
  (hk.prod (hn.prod hc)).of_enc_eq fun _ => rfl

/-- Frame the raw code of a one-output circuit with its unary input arity. -/
theorem nand_single_polytime_of_code {C : (a : α) → Circuit nandSignature (n a) 1}
    (hn : ComputableInPolyTime n enc encUnary) (hc : HasNandCode C enc) :
    ComputableInPolyTime
      (fun a => (⟨n a, C a⟩ : Σ n, Circuit nandSignature n 1)) enc encNandCircuit :=
  (hn.prod hc).of_enc_eq fun _ => rfl

/-- Read the parameter of a unary-encoded dependent index. -/
theorem fin_parameter (enc : α ↪ List Bool) (k : α → ℕ) :
    ComputableInPolyTime (fun q : Σ a, Fin (k a) => q.1) (Circuit.encWithFinUnary enc k) enc :=
  Circuit.computableInPolyTime_withFinUnary_fst id'

/-- Read the index of a unary-encoded dependent index. -/
theorem fin_index_unary (enc : α ↪ List Bool) (k : α → ℕ) :
    ComputableInPolyTime (fun q : Σ a, Fin (k a) => q.2.val)
      (Circuit.encWithFinUnary enc k) encUnary :=
  Circuit.computableInPolyTime_withFinUnary_val id'

/-- Compare two polynomial-time unary natural outputs. -/
theorem unary_le' {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a => decide (f a ≤ g a)) enc encBool :=
  binary_le' (unary_to_binary.comp hf) (unary_to_binary.comp hg)

/-- Strictly compare two polynomial-time unary natural outputs. -/
theorem unary_lt' {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a => decide (f a < g a)) enc encBool :=
  binary_lt' (unary_to_binary.comp hf) (unary_to_binary.comp hg)

/-- The input arity of the adder and the multiplier is computed in unary. -/
theorem double_arity_polytime :
    ComputableInPolyTime (fun u : ℕ => u + u + 2) encUnary encUnary :=
  unary_add' (unary_add' id' id') (const 2)

/-- A zero-gate prefix projection has the same serialized wire numbers at every input arity. -/
theorem prefix_wiring_code {m extra : α → ℕ} (hm : ComputableInPolyTime m enc encUnary) :
    HasNandCode (fun a => Circuit.wiring nandSignature (Fin.castAdd (extra a) : Fin (m a) → _))
      enc :=
  Circuit.computableInPolyTime_code_wiring hm
    (unary_to_binary.comp (fin_index_unary enc m))

/-- A zero-gate suffix projection adds the offset to each selected wire number. -/
theorem suffix_wiring_code {offset m : α → ℕ}
    (ho : ComputableInPolyTime offset enc encUnary) (hm : ComputableInPolyTime m enc encUnary) :
    HasNandCode (fun a => Circuit.wiring nandSignature (Fin.natAdd (offset a) : Fin (m a) → _))
      enc :=
  Circuit.computableInPolyTime_code_wiring hm (unary_to_binary.comp
    (unary_add' (ho.comp (fin_parameter enc m)) (fin_index_unary enc m)))

/-- The numeric input-wire index used for the padded adder. -/
theorem padded_add_inputs_val (u : ℕ) (j : Fin (u + u + 2)) :
    (paddedAddInputs u j).val =
      if j.val < u then j.val else if j.val < u + u then j.val + 2 else j.val - u := by
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j =>
      simp [paddedAddInputs, j.isLt]
    | right j =>
      have h₁ : ¬ u + j.val < u := by omega
      have h₂ : u + j.val < u + u := by omega
      simp only [paddedAddInputs, Fin.addCases_left, Fin.addCases_right, Function.comp_apply,
        Fin.val_castAdd, Fin.val_natAdd, h₁, h₂, ite_false, ite_true]
      omega
  | right j =>
    have h₁ : ¬ u + u + j.val < u := by omega
    have h₂ : ¬ u + u + j.val < u + u := by omega
    simp only [paddedAddInputs, Fin.addCases_right, Function.comp_apply, Fin.val_castAdd,
      Fin.val_natAdd, h₁, h₂, ite_false]
    omega

private theorem padded_add_inputs_code :
    HasNandCode (fun u => Circuit.wiring nandSignature (paddedAddInputs u)) encUnary := by
  apply Circuit.computableInPolyTime_code_wiring double_arity_polytime
  have hu := fin_parameter encUnary (fun u => u + u + 2)
  have hj := fin_index_unary encUnary (fun u => u + u + 2)
  have h := (unary_lt' hj hu).ite hj
    ((unary_lt' hj (unary_add' hu hu)).ite (unary_add' hj (const 2)) (unary_sub' hj hu))
  apply unary_to_binary.comp (h.of_enc_eq ?_)
  intro q
  rw [padded_add_inputs_val]
  simp only [decide_eq_true_eq]

/-- Pad each output word while preserving uniform polynomial-time generation. -/
theorem padded_add_code {A : (u : ℕ) → NandCircuit (u + u) (u + 1)}
    (hA : HasNandCode A encUnary) :
    HasNandCode (fun u => paddedAdd (A u)) encUnary := by
  have hn : ComputableInPolyTime (fun u : ℕ => (u + 2) + (u + 2)) encUnary encNat :=
    unary_to_binary.comp (unary_add' (unary_add' id' (const 2)) (unary_add' id' (const 2)))
  unfold paddedAdd
  apply Circuit.computableInPolyTime_code_append hn
  · exact Circuit.computableInPolyTime_code_comp hn (prefix_wiring_code id')
      (Circuit.computableInPolyTime_code_comp hn hA padded_add_inputs_code)
  · apply Circuit.computableInPolyTime_code_wiring (hm := const 2)
    have hu := fin_parameter encUnary (fun _ => 2)
    have hi := fin_index_unary encUnary (fun _ => 2)
    exact unary_to_binary.comp (unary_add' hu hi)

/-- The zero-padded word generator lists `u` copies of the zero wire followed by the constants. -/
theorem padded_zero_code {m u : α → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hu : ComputableInPolyTime u enc encUnary) :
    HasNandCode (fun a => paddedZero (m a) (u a)) enc := by
  unfold paddedZero
  apply Circuit.computableInPolyTime_code_wiring (unary_add' hu (const 2))
  have hp := fin_parameter enc (fun a => u a + 2)
  have hj := fin_index_unary enc (fun a => u a + 2)
  apply unary_to_binary.comp ((unary_add' (hm.comp hp) (unary_sub' hj (hu.comp hp))).of_enc_eq ?_)
  rintro ⟨a, j⟩
  congr 1
  induction j using Fin.addCases with
  | left j =>
    have hj : j.val ≤ u a := j.isLt.le
    simp [constWire, Nat.sub_eq_zero_of_le hj]
  | right j => simp

end LevelledHE.Lib.Arith

end
