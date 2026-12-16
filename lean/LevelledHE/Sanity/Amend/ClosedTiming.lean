module

public import LevelledHE.Defs.Amend.ClosedTiming
public import LevelledHE.Sanity.AppCircuit

/-! Checks of the typed closed-scheme machine encodings. -/

@[expose] public section

namespace LevelledHE.Sanity.Amend.ClosedTiming

open Cslib Turing.MultiTapeTM

theorem key_tag_ordinary (d : TransitionData) :
    encClosedEvalKey (.key d) = true :: true :: encTransitionData d := rfl

/-- Swapping the two exceptional tags would make the clear key carry the dummy tag. -/
theorem key_tags_clear_dummy :
    encClosedEvalKey .empty = [false] ∧ encClosedEvalKey .zero = [true, false] ∧
    encClosedEvalKey .empty ≠ [true, false] := by decide

theorem keys_in_field_order (k : ClosedKeys) :
    encClosedKeys k = encProd encPublicKey (encProd encClosedEvalKey encSecretKey)
      (k.pk, k.evk, k.sk) := rfl

/-- In this fixture, placing the secret key before the evaluation key changes the word. -/
theorem keys_reject_swapped_order :
    encClosedKeys ⟨.modulus 35, .zero, .factors 5 7⟩ ≠
      encProd encPublicKey (encProd encSecretKey encClosedEvalKey)
        (.modulus 35, .factors 5 7, .zero) := by decide

theorem eval_uses_constant_wires :
    encTypedClosedEvalInput (5, .zero, ⟨0, Sanity.AppCircuit.constWire true⟩, []) =
      encProd encUnary (encProd encClosedEvalKey (encProd encNandCircuit (encList encBits)))
        (5, .zero, ⟨2, Sanity.AppCircuit.constWire true⟩, []) := rfl

/-- Security parameter five takes five bits before framing in unary, unlike its binary code. -/
theorem eval_rejects_binary_parameter :
    encTypedClosedEvalInput (5, .zero, ⟨0, Sanity.AppCircuit.constWire true⟩, []) ≠
      encProd encNat (encProd encClosedEvalKey (encProd encNandCircuit (encList encBits)))
        (5, .zero, ⟨2, Sanity.AppCircuit.constWire true⟩, []) := by decide

end LevelledHE.Sanity.Amend.ClosedTiming

end
