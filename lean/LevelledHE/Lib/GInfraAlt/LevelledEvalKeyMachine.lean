module

public import LevelledHE.Lib.GLevelled.PublicKeyMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-! # Parse the levelled evaluation key without materializing typed point registers -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G Cslib Turing.MultiTapeTM ComputableInPolyTime
open GLevelled (encFrame encRawActionDescription readFrame_polyTime decodeActionDescription_polyTime)

/-- Description frame, order, point width, depth, base point and point payload. -/
abbrev EvalKeyPort := List Bool × ℕ × ℕ × ℕ × List Bool × List Bool

abbrev encEvalKeyPort : EvalKeyPort ↪ List Bool :=
  encProd encBits (encProd encNat (encProd encUnary (encProd encUnary (encProd encBits encBits))))

/-- The point functions read from the payload, with pair positions in key order. -/
def EvalKeyPort.pointPair (port : EvalKeyPort) (i : ℕ) : P2.RawPointPair port.2.2.1 :=
  let width := port.2.2.1
  let payload := port.2.2.2.2.2
  let start := 2 * width * i
  (fun k => payload[start + k.val]?.getD false,
    fun k => payload[start + width + k.val]?.getD false)

def EvalKeyPort.toRaw (J : ℕ) (port : EvalKeyPort) : RawLevelledKey J :=
  let L := port.2.2.2.1
  ⟨port.1, ⟨port.2.1, port.2.2.1, port.2.2.2.2.1⟩, L,
    ⟨fun i => port.pointPair i.val, fun i j => port.pointPair (L + 1 + i.val * J + j.val)⟩⟩

abbrev EvalKeyFields := ℕ × List Bool × P2.RawActionDescription × List Bool × List Bool
abbrev encEvalKeyFields : EvalKeyFields ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encRawActionDescription (encProd encBits encBits)))

def finishEvalKey (x : EvalKeyFields) : Option EvalKeyPort :=
  let desc := x.2.2.1
  let payload := x.2.2.2.2
  let L := natOfBits x.2.2.2.1
  let w := desc.pointBits
  if encNat L = x.2.2.2.1 ∧ 0 < w ∧ payload.length = 2 * w * (L + 1 + L * x.1) then
    some (x.2.1, desc.order, min payload.length w, min payload.length L, desc.basePoint, payload)
  else none

private theorem rawDescriptionFields_polyTime :
    ComputableInPolyTime (fun d : P2.RawActionDescription => (d.order, d.pointBits, d.basePoint))
      encRawActionDescription (encProd encNat (encProd encNat encBits)) :=
  .of_eq fun _ => rfl

private theorem finishEvalKey_polyTime :
    ComputableInPolyTime finishEvalKey encEvalKeyFields (encSilentOption encEvalKeyPort) := by
  have hx : ComputableInPolyTime (fun x => x) encEvalKeyFields encEvalKeyFields := id'
  have hdesc := rawDescriptionFields_polyTime.comp hx.snd'.snd'.fst'
  have hLword := hx.snd'.snd'.snd'.fst'
  have hL := Lib.Main.natOfBits_polyTime.comp hLword
  have hw := hdesc.snd'.fst'
  have hpay := hx.snd'.snd'.snd'.snd'
  have hpaylen := length_bits.comp hpay
  have hNatWord : ComputableInPolyTime (fun n => encNat n) encNat encBits := .of_eq fun _ => rfl
  have hcanonical := beq (hNatWord.comp hL) hLword
  have hsize := decide_eq' (unary_to_binary.comp hpaylen)
    (binary_mul' (binary_mul' (const 2) hw)
      (binary_add' (binary_add' hL (const 1))
        (binary_mul' hL (unary_to_binary.comp hx.fst'))))
  have hcheck := bool_and' hcanonical (bool_and' (binary_lt' (const 0) hw) hsize)
  have hresult := hx.snd'.fst'.prod (hdesc.fst'.prod
    ((binary_min_unary' hpaylen hw).prod ((binary_min_unary' hpaylen hL).prod
      (hdesc.snd'.snd'.prod hpay))))
  refine (hcheck.ite' ((optionSome encEvalKeyPort).comp hresult) (const none)).of_enc_eq ?_
  intro x
  simp only [finishEvalKey, Function.comp_apply, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

abbrev FramedEvalKey := ℕ × ℕ × List Bool × List Bool
abbrev encFramedEvalKey : FramedEvalKey ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encBits encBits))

def readEvalKeyDesc (x : FramedEvalKey × (List Bool × List Bool)) : Option EvalKeyPort :=
  (P2.decodeActionDescription x.1.1 x.1.2.2.1).bind fun desc =>
    finishEvalKey (x.1.2.1, x.1.2.2.1, desc, x.2.1, x.2.2)

private theorem readEvalKeyDesc_polyTime :
    ComputableInPolyTime readEvalKeyDesc (encProd encFramedEvalKey encFrame)
      (encSilentOption encEvalKeyPort) := by
  let e := encProd encFramedEvalKey encFrame
  have hp := fst encFramedEvalKey encFrame
  have hdesc := decodeActionDescription_polyTime.comp (hp.fst'.prod hp.snd'.snd'.fst')
  have hx := fst e encRawActionDescription
  have hd := snd e encRawActionDescription
  have hin := hx.fst'.snd'.fst'.prod (hx.fst'.snd'.snd'.fst'.prod (hd.prod hx.snd'))
  refine (optionElimWithInput (body := fun x desc =>
    finishEvalKey (x.1.2.1, x.1.2.2.1, desc, x.2.1, x.2.2)) hdesc (const none) (finishEvalKey_polyTime.comp hin)).of_enc_eq ?_
  intro x
  unfold readEvalKeyDesc
  simp only [Function.comp_apply]
  cases P2.decodeActionDescription x.1.1 x.1.2.2.1 <;> rfl

def readEvalKeyDepth (x : FramedEvalKey) : Option EvalKeyPort :=
  (P2.readFrame x.2.2.2).bind fun parts => readEvalKeyDesc (x, parts)

private theorem readEvalKeyDepth_polyTime :
    ComputableInPolyTime readEvalKeyDepth encFramedEvalKey (encSilentOption encEvalKeyPort) := by
  have hx : ComputableInPolyTime (fun x => x) encFramedEvalKey encFramedEvalKey := id'
  have hframe := readFrame_polyTime.comp hx.snd'.snd'.snd'
  refine (optionElimWithInput (body := fun x parts => readEvalKeyDesc (x, parts))
    hframe (const none) readEvalKeyDesc_polyTime).of_enc_eq ?_
  intro x
  unfold readEvalKeyDepth
  simp only [Function.comp_apply]
  cases P2.readFrame x.2.2.2 <;> rfl

/-- Keep point words in their original payload and bound unary fields by its length. -/
def readEvalKeyPort (b J : ℕ) (word : List Bool) : Option EvalKeyPort :=
  (P2.readFrame word).bind fun parts => readEvalKeyDepth (b, J, parts.1, parts.2)

theorem readEvalKeyPort_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × List Bool => readEvalKeyPort x.1 x.2.1 x.2.2)
      (encProd encUnary (encProd encUnary encBits)) (encSilentOption encEvalKeyPort) := by
  let e := encProd encUnary (encProd encUnary encBits)
  have hx : ComputableInPolyTime (fun x => x) e e := id'
  have hframe := readFrame_polyTime.comp hx.snd'.snd'
  have hp := fst e encFrame
  have hf := snd e encFrame
  have hstep := readEvalKeyDepth_polyTime.comp (hp.fst'.prod (hp.snd'.fst'.prod hf))
  refine (optionElimWithInput (body := fun (x : ℕ × ℕ × List Bool) parts => readEvalKeyDepth (x.1, x.2.1, parts))
    hframe (const none) hstep).of_enc_eq ?_
  intro x
  unfold readEvalKeyPort
  simp only [Function.comp_apply]
  cases P2.readFrame x.2.2 <;> rfl

private theorem finishEvalKey_agreement (J : ℕ) (pp : List Bool)
    (desc : P2.RawActionDescription) (depthWord payload : List Bool) :
    (finishEvalKey (J, pp, desc, depthWord, payload)).map (EvalKeyPort.toRaw J) =
      (let L := natOfBits depthWord
       let width := desc.pointBits
       if encNat L = depthWord ∧ 0 < width ∧ payload.length = 2 * width * (L + 1 + L * J) then
         let pair (i : ℕ) :=
           let start := 2 * width * i
           (fun k : Fin width => payload[start + k.val]?.getD false,
             fun k : Fin width => payload[start + width + k.val]?.getD false)
         some (⟨pp, desc, L, ⟨fun i => pair i.val, fun i j => pair (L + 1 + i.val * J + j.val)⟩⟩ :
           RawLevelledKey J)
       else none) := by
  unfold finishEvalKey
  dsimp only
  split <;> rename_i h
  · obtain ⟨_, hpos, hlen⟩ := h
    let L := natOfBits depthWord
    let w := desc.pointBits
    have h₁ : w ≤ payload.length := by
      rw [hlen]
      exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2)).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0 < L + 1 + L * J))
    have h₂ : L ≤ payload.length := by
      rw [hlen]
      change L ≤ 2 * w * (L + 1 + L * J)
      exact (show L ≤ L + 1 + L * J by omega).trans
        (Nat.le_mul_of_pos_left _ (show 0 < 2 * w by omega))
    rw [Nat.min_eq_right h₁, Nat.min_eq_right h₂]
    cases desc
    rfl
  · rfl

/-- The packed parser accepts and rejects exactly the same words as the typed parser. -/
theorem readEvalKeyPort_agreement (b J : ℕ) (word : List Bool) :
    (readEvalKeyPort b J word).map (EvalKeyPort.toRaw J) = readLevelledEvalKey b J word := by
  unfold readEvalKeyPort readLevelledEvalKey
  cases hf : P2.readFrame word with
  | none => rfl
  | some frame =>
    obtain ⟨pp, rest⟩ := frame
    cases ht : P2.readFrame rest with
    | none =>
      cases hd : P2.decodeActionDescription b pp <;>
        simp [readEvalKeyDepth, ht, hd, Bind.bind, Option.bind]
    | some frame =>
      obtain ⟨depthWord, payload⟩ := frame
      cases hd : P2.decodeActionDescription b pp with
      | none => simp [readEvalKeyDepth, readEvalKeyDesc, ht, hd, Bind.bind, Option.bind]
      | some desc =>
        simpa only [readEvalKeyDepth, readEvalKeyDesc, ht, hd, Bind.bind, Option.bind] using
          finishEvalKey_agreement J pp desc depthWord payload

end LevelledHE.Lib.GInfraAlt
end
