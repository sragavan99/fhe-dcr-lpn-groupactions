module

public import LevelledHE.Lib.GClosed.DecBranches
public import LevelledHE.Lib.GClosed.DecData
import LevelledHE.Lib.Main.FormatTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GSetupAlt Cslib Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encNat encBool)

abbrev ClosedDecContext := ℕ × ℕ × List Bool
abbrev encClosedDecContext : ClosedDecContext ↪ List Bool :=
  encProd encUnary (encProd encUnary encBits)

abbrev ClosedDecFields := List Bool × DescriptionHeader × List Bool
abbrev encClosedDecFields : ClosedDecFields ↪ List Bool :=
  encProd encBits (encProd DescriptionHeader.enc encBits)

abbrev ClosedDecReady := ClosedDecContext × ClosedDecFields
abbrev encClosedDecReady : ClosedDecReady ↪ List Bool :=
  encProd encClosedDecContext encClosedDecFields

def prepTapeBits (x : ClosedDecReady) : ℕ :=
  min x.2.2.2.length x.2.2.1.tapeBits

def decCohInput (x : ClosedDecReady) : List Bool × List Bool :=
  (x.2.1, x.2.2.2.take (prepTapeBits x))

def decSecretWord (x : ClosedDecReady) : List Bool :=
  x.2.2.2.drop (prepTapeBits x)

def decPayload (x : ClosedDecReady) : List Bool :=
  x.1.2.2.drop 1

def ClosedDecValid (x : ClosedDecReady) : Prop :=
  x.2.2.2.length = x.2.2.1.tapeBits + x.1.1 ∧ x.1.2.2 ≠ []

instance (x : ClosedDecReady) : Decidable (ClosedDecValid x) :=
  inferInstanceAs (Decidable (x.2.2.2.length = x.2.2.1.tapeBits + x.1.1 ∧ x.1.2.2 ≠ []))

def ClosedDecNeedsCoh (x : ClosedDecReady) : Prop :=
  ClosedDecValid x ∧ x.1.2.2.headD false = false ∧ (decPayload x).length = 2 * x.2.2.1.pointBits

instance (x : ClosedDecReady) : Decidable (ClosedDecNeedsCoh x) :=
  inferInstanceAs (Decidable (ClosedDecValid x ∧ x.1.2.2.headD false = false ∧
    (decPayload x).length = 2 * x.2.2.1.pointBits))

def closedDecReadyFresh (x : ClosedDecReady × ReversibleCircuit) : Bool :=
  let data := x.1
  let word := decPayload data
  let desc := data.2.2.1
  closedFreshDecWord (data.1.1, min word.length desc.pointBits, desc.order,
    x.2, natOfBits (decSecretWord data), word)

def closedDecReadyOther (x : ClosedDecReady) : Bool :=
  if ClosedDecValid x ∧ x.1.2.2.headD false = true then
    levelledDec ⟨x.1.1⟩ x.1.2.1 (decSecretWord x) (decPayload x)
  else false

def closedDecReady (F : ActionFamily) (x : ClosedDecReady) : Bool :=
  if ClosedDecNeedsCoh x then closedDecReadyFresh (x, F.coh (decCohInput x))
  else closedDecReadyOther x

private theorem decDescFields_polyTime :
    ComputableInPolyTime
      (fun x : ClosedDecReady => (x.2.2.1.order, x.2.2.1.pointBits, x.2.2.1.baseWord, x.2.2.1.tapeBits))
      encClosedDecReady (encProd encNat (encProd encNat (encProd encBits encNat))) := by
  have hdesc := (snd encClosedDecContext encClosedDecFields).snd'.fst'
  exact (ComputableInPolyTime.of_eq
    (encOut := encProd encNat (encProd encNat (encProd encBits encNat)))
    (f := fun d : DescriptionHeader => (d.order, d.pointBits, d.baseWord, d.tapeBits))
    (fun _ => rfl)).comp hdesc

private theorem prepTapeBits_polyTime :
    ComputableInPolyTime prepTapeBits encClosedDecReady encUnary := by
  have hword := (snd encClosedDecContext encClosedDecFields).snd'.snd'
  exact binary_min_unary' (length_bits.comp hword) decDescFields_polyTime.snd'.snd'.snd'

theorem decCohInput_polyTime :
    ComputableInPolyTime decCohInput encClosedDecReady encCohInput := by
  have hfield := snd encClosedDecContext encClosedDecFields
  exact hfield.fst'.prod (bitsTakeWithInput hfield.snd'.snd' prepTapeBits_polyTime)

private theorem decSecretWord_polyTime :
    ComputableInPolyTime decSecretWord encClosedDecReady encBits :=
  bitsDropWithInput (snd encClosedDecContext encClosedDecFields).snd'.snd' prepTapeBits_polyTime

private theorem decPayload_polyTime :
    ComputableInPolyTime decPayload encClosedDecReady encBits :=
  bitsDropWithInput (fst encClosedDecContext encClosedDecFields).snd'.snd' (const 1)

private theorem closedDecValid_polyTime :
    ComputableInPolyTime (fun x => decide (ClosedDecValid x)) encClosedDecReady encBool := by
  have hb := (fst encClosedDecContext encClosedDecFields).fst'
  have hc := (fst encClosedDecContext encClosedDecFields).snd'.snd'
  have hfield := (snd encClosedDecContext encClosedDecFields).snd'.snd'
  have hlen := (unary_to_binary.comp (length_bits.comp hfield)).decide_eq'
    (binary_add' decDescFields_polyTime.snd'.snd'.snd' (unary_to_binary.comp hb))
  have hct := bool_not.comp (hc.decide_eq' (const []))
  refine (bool_and.comp (hlen.prod hct)).of_enc_eq fun x => congrArg encBool ?_
  simp only [ClosedDecValid, Function.comp_apply]
  by_cases hf : x.2.2.2.length = x.2.2.1.tapeBits + x.1.1 <;>
    by_cases hw : x.1.2.2 = [] <;> simp [hf, hw]

theorem closedDecNeedsCoh_polyTime :
    ComputableInPolyTime (fun x => decide (ClosedDecNeedsCoh x)) encClosedDecReady encBool := by
  have hc := (fst encClosedDecContext encClosedDecFields).snd'.snd'
  have htag := (headD (encA := encBool) (encL := encBits) false).comp hc
  have hwidth := (unary_to_binary.comp (length_bits.comp decPayload_polyTime)).decide_eq'
    (binary_mul' (const 2) decDescFields_polyTime.snd'.fst')
  refine (closedDecValid_polyTime.decide_and ((htag.decide_eq' (const false)).decide_and hwidth)).of_enc_eq
    fun x => congrArg encBool ?_
  simp [ClosedDecNeedsCoh, Bool.decide_and]

theorem closedDecReadyFresh_polyTime :
    ComputableInPolyTime closedDecReadyFresh
      (encProd encClosedDecReady ReversibleCircuit.enc) encBool := by
  have hd := fst encClosedDecReady ReversibleCircuit.enc
  have hc := snd encClosedDecReady ReversibleCircuit.enc
  have hb := (fst encClosedDecContext encClosedDecFields).fst'.comp hd
  have hdesc := decDescFields_polyTime.comp hd
  have hword := decPayload_polyTime.comp hd
  have hwidth := binary_min_unary' (length_bits.comp hword) hdesc.snd'.fst'
  have hs := Lib.Main.natOfBits_polyTime.comp (decSecretWord_polyTime.comp hd)
  exact closedFreshDecWord_polyTime.comp (hb.prod (hwidth.prod (hdesc.fst'.prod (hc.prod (hs.prod hword)))))

theorem closedDecReadyOther_polyTime :
    ComputableInPolyTime closedDecReadyOther encClosedDecReady encBool := by
  have hctx := fst encClosedDecContext encClosedDecFields
  have htag := (headD (encA := encBool) (encL := encBits) false).comp hctx.snd'.snd'
  have he := levelledDec_polyTime.comp (hctx.fst'.prod
    (hctx.snd'.fst'.prod (decSecretWord_polyTime.prod decPayload_polyTime)))
  refine (ite' (closedDecValid_polyTime.decide_and (htag.decide_eq' (const true))) he (const false)).of_enc_eq
    fun x => congrArg encBool ?_
  simp [closedDecReadyOther, Bool.decide_and, decide_eq_true_eq]

theorem closedDecReady_eq (F : ActionFamily) (p : Params) (sk ciphertext : List Bool)
    (fields : ClosedDecFields) (h : readClosedKey F p.b sk = some fields) :
    closedDecReady F ((p.b, p.nu, ciphertext), fields) = closedDec F p sk ciphertext := by
  obtain ⟨pp, desc, fields⟩ := fields
  cases ciphertext with
  | nil => simp [closedDecReady, closedDecReadyOther, ClosedDecNeedsCoh, ClosedDecValid, closedDec, h]
  | cons tag word =>
    by_cases hfields : fields.length = desc.tapeBits + p.b
    · have hslen : (fields.drop desc.tapeBits).length = p.b := by
        rw [List.length_drop, hfields, Nat.add_sub_cancel_left]
      cases tag
      · by_cases hpoint : word.length = 2 * desc.pointBits
        · have hpt : min (2 * desc.pointBits) desc.pointBits = desc.pointBits := Nat.min_eq_right (by omega)
          simp [closedDecReady, ClosedDecNeedsCoh, ClosedDecValid, closedDecReadyFresh,
            decCohInput, decPayload, decSecretWord, prepTapeBits, closedDec, h,
            decodeClosedSecretFields, hfields, hpoint, hpt, closedFreshDecWord_eq]
        · simp [closedDecReady, ClosedDecNeedsCoh, ClosedDecValid, closedDecReadyOther,
            decPayload, closedDec, h, decodeClosedSecretFields, hfields, P2.decodePointPair, hpoint]
      · simp [closedDecReady, ClosedDecNeedsCoh, ClosedDecValid, closedDecReadyOther, decPayload,
          decSecretWord, prepTapeBits, closedDec, h, decodeClosedSecretFields, hfields]
        exact (evaluatedDec_eq_levelledDec p _ _ hslen).symm
    · cases tag <;> simp [closedDecReady, ClosedDecNeedsCoh, ClosedDecValid,
        closedDecReadyOther, closedDec, h, decodeClosedSecretFields, hfields]

end LevelledHE.Lib.GClosed
end
