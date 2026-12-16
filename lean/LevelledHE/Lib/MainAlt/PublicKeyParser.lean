module

public import LevelledHE.Lib.Main.Wrapper
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial

/-! Polynomial-time parsing of the D6 wrapper's public word. -/

@[expose] public section

namespace LevelledHE.Lib.MainAlt

open Turing.MultiTapeTM

private def transitionDataDecoder : Decoder encTransitionData :=
  let values := Decoder.nat.list
  let vectors := values.list
  let fields := Decoder.nat.pair (Decoder.nat.pair (vectors.list.pair (vectors.pair values)))
  fields.map
    (fun (n, n', a, y, monomials) => ⟨n, n', a, y, monomials⟩)
    (fun data => (data.N, data.N', data.A, data.y, data.monomials))
    (fun _ => rfl) (fun _ => rfl)

private def evalKeyDecoder : Decoder encEvalKey :=
  let values := Decoder.nat.list
  let vectors := values.list
  let fields := values.pair (vectors.pair (vectors.pair transitionDataDecoder.list.list))
  fields.map
    (fun (boundary, inner, keyBits, transitions) => ⟨boundary, inner, keyBits, transitions⟩)
    (fun key => (key.boundary, key.inner, key.keyBits, key.transitions))
    (fun _ => rfl) (fun _ => rfl)

private def publicKeyDecoder : Decoder encPublicKey :=
  (Decoder.unit.sum Decoder.nat).map
    (fun
      | .inl _ => .empty
      | .inr n => .modulus n)
    encPublicKey_toSum (fun key => by cases key <;> rfl)
    (fun payload => by cases payload <;> rfl)

private def evaluationKeyDecoder : Decoder encEvaluationKey :=
  (Decoder.unit.sum (Decoder.unit.sum evalKeyDecoder)).map
    (fun
      | .inl _ => .empty
      | .inr (.inl _) => .zero
      | .inr (.inr key) => .key key)
    encEvaluationKey_toSum (fun key => by cases key <;> rfl)
    (fun payload => by
      rcases payload with _ | _ | _
      all_goals rfl)

/-- The strict decoder checks the complete word against the existing public-part encoding. -/
private def strictPublicPartDecoder : PartialDecoder encPublicPart :=
  PartialDecoder.ofDecoder (publicKeyDecoder.pair evaluationKeyDecoder)

/-- The wrapper recovers both public keys in polynomial time, including its empty-key fallback
on words that do not encode a public part. -/
theorem public_key_pair_polyTime :
    ComputableInPolyTime (fun w : List Bool => (pkOfWord w, Main.evkOfWord w))
      encBits encPublicPart := by
  have hparse : ComputableInPolyTime
      (fun w => (strictPublicPartDecoder.decode w).getD (PublicKey.empty, EvaluationKey.empty))
      encBits encPublicPart :=
    ComputableInPolyTime.optionGetDWithInput strictPublicPartDecoder.computable
      (ComputableInPolyTime.const _)
  refine hparse.of_enc_eq fun w => ?_
  classical
  unfold pkOfWord Main.evkOfWord
  by_cases h : ∃ key, encPublicPart key = w
  · rw [dite_eq_left h, dite_eq_left h]
    have hdecode := (strictPublicPartDecoder.decode_eq_some_iff w _).2 (Classical.choose_spec h)
    rw [hdecode]
    rfl
  · simp only [dite_eq_right h, (strictPublicPartDecoder.decode_eq_none_iff w).2 h]
    rfl

end LevelledHE.Lib.MainAlt

end
