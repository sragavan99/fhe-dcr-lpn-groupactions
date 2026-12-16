module

public import LevelledHE.Defs.P2.Scheme
import LevelledHE.Sanity.P2.LevelledCodecs
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.PartialDecoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # Strict parsing of circuit words used by the evaluators -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open P2 (BooleanCircuit)

abbrev RawNandCode := ℕ × (List (NandOp × List ℕ) × List ℕ)

abbrev encRawNandCode : RawNandCode ↪ List Bool :=
  encProd encUnary (Circuit.encCode encNandOp)

private def rawNandCodeDecoder : PartialDecoder encRawNandCode :=
  (PartialDecoder.ofDecoder Decoder.unary).pair (Circuit.partialDecoderCode
    (PartialDecoder.checked (fun _ => some NandOp.nand) (fun a => by cases a; rfl) (const _)))

private def rawNandCodeValid (x : RawNandCode) : Bool :=
  codeCheck nandSignature x.1 x.2.1 && decide (x.2.2.length = 1) &&
    decide (x.2.2.getD 0 0 < x.1 + x.2.1.length)

private theorem rawNandCodeValid_iff (x : RawNandCode) :
    rawNandCodeValid x = true ↔ (Circuit.ofCode (σ := nandSignature) x.1 1 x.2).isSome := by
  rw [rawNandCodeValid, Circuit.isSome_ofCode_iff, Bool.and_eq_true, Bool.and_eq_true,
    codeCheck_eq_true_iff]
  rcases x.2.2 with _ | ⟨a, _ | _⟩ <;> simp

private theorem rawNandCodeValid_polyTime :
    ComputableInPolyTime rawNandCodeValid encRawNandCode encBool := by
  let code := Circuit.encCode encNandOp
  have hn := fst encUnary code
  have hg := (snd encUnary code).fst'
  have ho := (snd encUnary code).snd'
  have hcheck := Circuits.computableInPolyTime_codeCheck (σ := nandSignature)
    (const 2 : ComputableInPolyTime (fun _ => 2) encNandOp encNat) hn hg
  have hlen := (length_list' ho).decide_eq' (const 1)
  have hout := binary_lt' (listGetDWithInput ho (const 0) 0)
    (unary_to_binary.comp (unary_add' hn (length_list' hg)))
  exact ((hcheck.bool_and' hlen).bool_and' hout).of_enc_eq fun _ => by
    rfl

private def acceptedCode (word : List Bool) : Option RawNandCode :=
  (rawNandCodeDecoder.decode word).bind fun x => if rawNandCodeValid x then some x else none

private theorem acceptedCode_polyTime :
    ComputableInPolyTime acceptedCode encBits (encSilentOption encRawNandCode) := by
  let step (_ : List Bool) (x : RawNandCode) : Option RawNandCode :=
    if rawNandCodeValid x then some x else none
  have hstep : ComputableInPolyTime (fun x : List Bool × RawNandCode => step x.1 x.2)
      (encProd encBits encRawNandCode) (encSilentOption encRawNandCode) :=
    (rawNandCodeValid_polyTime.comp (snd encBits encRawNandCode)).ite'
      ((optionSome encRawNandCode).comp (snd encBits encRawNandCode)) (const none)
  refine (rawNandCodeDecoder.computable.optionElimWithInput (body := step) (const none) hstep).of_enc_eq ?_
  intro word
  unfold acceptedCode
  cases rawNandCodeDecoder.decode word <;> rfl

private theorem decode_word_of_some {word : List Bool} {C : BooleanCircuit}
    (h : BooleanCircuit.decode word = some C) : BooleanCircuit.enc C = word := by
  unfold BooleanCircuit.decode at h
  simp only [Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, _, hc⟩ := h
  split at hc
  · obtain rfl := Option.some.inj hc
    assumption
  · simp at hc

/-- The raw circuit parser is polynomial time, including rejection of malformed words. -/
theorem decodeNandCircuit_polyTime :
    ComputableInPolyTime BooleanCircuit.decode encBits (encSilentOption BooleanCircuit.enc) := by
  refine acceptedCode_polyTime.of_enc_eq ?_
  intro word
  cases h : rawNandCodeDecoder.decode word with
  | none =>
    have hh := (rawNandCodeDecoder.decode_eq_none_iff word).mp h
    cases hd : BooleanCircuit.decode word with
    | none => simp only [acceptedCode, h, Option.bind_none, encSilentOption_none]
    | some C =>
      exact (hh ⟨(C.1, C.2.code), decode_word_of_some hd⟩).elim
  | some x =>
    have hx := (rawNandCodeDecoder.decode_eq_some_iff word x).mp h
    cases hc : Circuit.ofCode (σ := nandSignature) x.1 1 x.2 with
    | none =>
      have hf : rawNandCodeValid x = false := by
        apply Bool.eq_false_iff.mpr
        intro htrue
        have hs := (rawNandCodeValid_iff x).mp htrue
        simp [hc] at hs
      have hd : BooleanCircuit.decode word = none := by
        cases hd : BooleanCircuit.decode word with
        | none => rfl
        | some C =>
          have hcode : (C.1, C.2.code) = x :=
            encRawNandCode.injective ((decode_word_of_some hd).trans hx.symm)
          rw [← hcode, Circuit.ofCode_code] at hc
          cases hc
      simp only [acceptedCode, h, Option.bind_some, hf, Bool.false_eq_true, ite_false, hd,
        encSilentOption_none]
    | some circuit =>
      have hv : rawNandCodeValid x = true := (rawNandCodeValid_iff x).mpr (by simp [hc])
      have hcode := Circuit.code_of_ofCode_eq_some hc
      let C : BooleanCircuit := ⟨x.1, circuit⟩
      have hword : BooleanCircuit.enc C = word := by
        rw [Circuit.encCircuit_apply, hcode]
        exact hx
      have hd : BooleanCircuit.decode word = some C := by
        rw [← hword, Sanity.P2.LevelledCodecs.booleanCircuit_decode_enc]
      simp only [acceptedCode, h, Option.bind_some, hv, ite_true, hd, encSilentOption_some, hword, hx]

end LevelledHE.Lib.GInfraAlt

end
