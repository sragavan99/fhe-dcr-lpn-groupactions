module

public import LevelledHE.Statements.thm_p1_levelled
public import LevelledHE.Proofs.lem_dec_circuit
public import LevelledHE.Proofs.lem_paillier
public import LevelledHE.Proofs.lem_window
public import LevelledHE.Proofs.thm_levelled_correct
public import LevelledHE.Proofs.thm_levelled_secure
public import LevelledHE.Lib.Main.Security
public import LevelledHE.Lib.Main.Correctness
public import LevelledHE.Lib.Main.EvalTime

/-! Proof of `thm:p1-levelled`, using the fixed-width D6 wrapper of the levelled construction. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability LevelledHE.Lib.Main Turing.MultiTapeTM

theorem thm_p1_levelled : Statements.thm_p1_levelled := by
  refine ⟨65536, ?_⟩
  intro εD εL δ hεD hεL hδ hδ₁ hmin θ hθ hθD hθδ hDCR hLPN
  obtain ⟨α, δ', htemplate⟩ := ((lem_window εD δ εL hδ hδ₁ hεD hεL).2 hmin).2 θ hθ hθD hθδ
  obtain ⟨nandGen, identGen, hGen⟩ := lem_dec_circuit.2
  let S : LevelledSetup := ⟨α, θ, δ', nandGen, identGen⟩
  obtain ⟨_, _, hcorrect, _, _, _, ⟨p, hp⟩, _⟩ :=
    thm_levelled_correct εD δ εL hδ hδ₁ hεD hεL S htemplate hGen
  have hsecure := thm_levelled_secure εD δ εL hδ hδ₁ hεD hεL S htemplate hDCR hLPN
  obtain ⟨clocks, hclocks, htime⟩ := raw_clocks S p hp
  let E := wrappedScheme S clocks
  have hany : E.AnyArityCorrect := wrapped_anyArityCorrect lem_paillier S clocks hclocks hcorrect
  refine ⟨E, secretWidth S, ciphertextWidth S, ?_, hany, ciphertextWidth_bound S hθ⟩
  exact {
    correct := Sanity.Delta.anyArityCorrect_imp_correct E hany
    fixedWidth := wrapped_fixedWidth S clocks
    compact := ciphertextWidth_polyBounded S hθ
    evaluate_length_le := fun n _ keys _ C _ cs c hc =>
      (wrapped_evaluate_length S clocks n keys.1 C cs c hc).le
    keyGen_ppt := wrapped_keyGen_ppt S clocks p hp hθ
    encrypt_ppt := wrapped_encrypt_ppt S clocks htime p hp hθ
    evaluate_ppt := wrapped_evaluate_ppt S clocks htime p hp hθ
    decrypt_polyTime := wrapped_decrypt_polyTime S clocks htime p hp hθ
    secure := wrapped_secure S clocks hclocks p hp hθ hsecure }

end LevelledHE

end
