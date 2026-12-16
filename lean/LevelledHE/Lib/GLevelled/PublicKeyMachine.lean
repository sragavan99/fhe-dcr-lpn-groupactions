module

public import LevelledHE.Lib.GCycle.Codec
public import LevelledHE.Lib.Main.FormatTime
public import LevelledHE.Lib.GSetupAlt.DecMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Cslib Cslib.Encoding
open Turing.MultiTapeTM ComputableInPolyTime

abbrev encFrame : (List Bool × List Bool) ↪ List Bool := encProd Encoding.encBits Encoding.encBits

private theorem readFrame_some {word left right : List Bool}
    (h : P2.readFrame word = some (left, right)) : word = delimit left ++ right := by
  induction word using P2.readFrame.induct generalizing left right with
  | case1 rest =>
    simp only [P2.readFrame, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | case2 bit rest ih =>
    simp only [P2.readFrame, Option.map_eq_some_iff] at h
    obtain ⟨⟨body, suffix⟩, hRead, hPart⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPart
    rw [ih hRead]
    rfl
  | case3 word h1 h2 =>
    cases word with
    | nil => contradiction
    | cons head tail =>
      cases head with
      | false => exact (h1 tail rfl).elim
      | true =>
        cases tail with
        | nil => contradiction
        | cons bit rest => exact (h2 bit rest rfl).elim

private def frameOK (word : List Bool) : Bool :=
  (delimit (undelimit word) ++ dropDelimited word) == word

private theorem readFrame_eq (word : List Bool) :
    P2.readFrame word = if frameOK word then some (undelimit word, dropDelimited word) else none := by
  cases hRead : P2.readFrame word with
  | none =>
    by_cases h : frameOK word = true
    · have he : delimit (undelimit word) ++ dropDelimited word = word := beq_iff_eq.mp h
      exact False.elim (by rw [← he, GCycle.readFrame_delimit_append] at hRead; contradiction)
    · exact (ite_eq_right h).symm
  | some parts =>
    obtain ⟨left, right⟩ := parts
    have he := readFrame_some hRead
    rw [he]
    simp only [frameOK, undelimit_delimit_append, dropDelimited_delimit_append, beq_self_eq_true,
      ite_true]

private theorem frameOK_polyTime : ComputableInPolyTime frameOK Encoding.encBits encBool := by
  exact ComputableInPolyTime.beq
    ((ComputableInPolyTime.delimit.comp ComputableInPolyTime.undelimit).bitsAppend
      ComputableInPolyTime.dropDelimited) id'

theorem readFrame_polyTime :
    ComputableInPolyTime P2.readFrame Encoding.encBits (encSilentOption encFrame) := by
  exact (ComputableInPolyTime.ite frameOK_polyTime
    ((optionSome encFrame).comp (ComputableInPolyTime.undelimit.prod ComputableInPolyTime.dropDelimited))
    (const none)).of_enc_eq fun word => by rw [readFrame_eq]; rfl

def encRawActionDescription : P2.RawActionDescription ↪ List Bool :=
  (⟨fun d => (d.order, d.pointBits, d.basePoint), by
      intro l r h
      cases l
      cases r
      simpa using h⟩ : P2.RawActionDescription ↪ ℕ × ℕ × List Bool).trans
    (encProd encNat (encProd encNat Encoding.encBits))

private def checkedRawDescription (x : ℕ × List Bool) : Option P2.RawActionDescription :=
  let orderWord := undelimit x.2
  let tail := dropDelimited x.2
  let widthWord := undelimit tail
  let baseHeader := dropDelimited tail
  let base := undelimit baseHeader
  let order := natOfBits orderWord
  let width := natOfBits widthWord
  if frameOK x.2 && frameOK tail && frameOK baseHeader &&
      decide (encNat order = orderWord ∧ encNat width = widthWord ∧
        2 ^ (x.1 - 1) ≤ order ∧ order < 2 ^ x.1 ∧ base.length = width) then
    some ⟨order, width, base⟩
  else none

private theorem checkedRawDescription_eq (x : ℕ × List Bool) :
    checkedRawDescription x = P2.decodeActionDescription x.1 x.2 := by
  by_cases h₀ : frameOK x.2 = true
  · by_cases h₁ : frameOK (dropDelimited x.2) = true
    · by_cases h₂ : frameOK (dropDelimited (dropDelimited x.2)) = true
      · simp only [checkedRawDescription, P2.decodeActionDescription, readFrame_eq, h₀, h₁, h₂,
          ite_true, Bool.true_and, decide_eq_true_eq, bind, Option.bind]
      · simp [checkedRawDescription, P2.decodeActionDescription, readFrame_eq, h₀, h₁, h₂]
    · simp [checkedRawDescription, P2.decodeActionDescription, readFrame_eq, h₀, h₁]
  · simp [checkedRawDescription, P2.decodeActionDescription, readFrame_eq, h₀]

theorem decodeActionDescription_polyTime :
    ComputableInPolyTime (fun x : ℕ × List Bool => P2.decodeActionDescription x.1 x.2)
      (encProd encUnary Encoding.encBits) (encSilentOption encRawActionDescription) := by
  let input := encProd encUnary Encoding.encBits
  have htail : ComputableInPolyTime (fun x => dropDelimited x.2) input Encoding.encBits :=
    ComputableInPolyTime.dropDelimited.comp (snd _ _)
  have hbaseHeader : ComputableInPolyTime (fun x => dropDelimited (dropDelimited x.2)) input Encoding.encBits :=
    ComputableInPolyTime.dropDelimited.comp htail
  have horderWord : ComputableInPolyTime (fun x => undelimit x.2) input Encoding.encBits :=
    ComputableInPolyTime.undelimit.comp (snd _ _)
  have hwidthWord : ComputableInPolyTime (fun x => undelimit (dropDelimited x.2)) input Encoding.encBits :=
    ComputableInPolyTime.undelimit.comp htail
  have hbase : ComputableInPolyTime (fun x => undelimit (dropDelimited (dropDelimited x.2))) input Encoding.encBits :=
    ComputableInPolyTime.undelimit.comp hbaseHeader
  have horder := Lib.Main.natOfBits_polyTime.comp horderWord
  have hwidth := Lib.Main.natOfBits_polyTime.comp hwidthWord
  have hpowHi := binary_two_pow.comp (fst encUnary Encoding.encBits)
  have hpowLo : ComputableInPolyTime (fun x : ℕ × List Bool => 2 ^ (x.1 - 1)) input encNat :=
    binary_two_pow.comp (unary_sub' (fst encUnary Encoding.encBits) (const 1))
  have hNatWord : ComputableInPolyTime (fun n => encNat n) encNat Encoding.encBits := .of_eq fun _ => rfl
  have horderCanonical := ComputableInPolyTime.beq (hNatWord.comp horder) horderWord
  have hwidthCanonical := ComputableInPolyTime.beq (hNatWord.comp hwidth) hwidthWord
  have hsize := ComputableInPolyTime.beq (unary_to_binary.comp (length_bits.comp hbase)) hwidth
  have hRange := bool_and' (binary_le' hpowLo horder) (bool_and' (binary_lt' horder hpowHi) hsize)
  have hFrames := bool_and' (frameOK_polyTime.comp (snd encUnary Encoding.encBits))
    (bool_and' (frameOK_polyTime.comp htail) (frameOK_polyTime.comp hbaseHeader))
  have hCheck := bool_and' hFrames (bool_and' horderCanonical (bool_and' hwidthCanonical hRange))
  have hBody : ComputableInPolyTime
      (fun x : ℕ × List Bool => (⟨natOfBits (undelimit x.2), natOfBits (undelimit (dropDelimited x.2)),
        undelimit (dropDelimited (dropDelimited x.2))⟩ : P2.RawActionDescription))
      input encRawActionDescription :=
    (horder.prod (hwidth.prod hbase)).of_enc_eq fun _ => rfl
  refine (ComputableInPolyTime.ite hCheck ((optionSome encRawActionDescription).comp hBody)
    (const none)).of_enc_eq fun x => ?_
  rw [← checkedRawDescription_eq x]
  simp only [checkedRawDescription, Bool.beq_eq_decide_eq, Bool.decide_and, Bool.and_assoc, Function.comp_def]

abbrev LevelledPublicPort := List Bool × P2.RawActionDescription × P2.PointPair (List Bool)

abbrev encLevelledPublicPort : LevelledPublicPort ↪ List Bool :=
  encProd Encoding.encBits (encProd encRawActionDescription encFrame)

private def checkedPublicKey (x : ℕ × List Bool) : Option LevelledPublicPort :=
  let pp := undelimit x.2
  let payload := dropDelimited x.2
  if frameOK x.2 then
    (P2.decodeActionDescription x.1 pp).elim none fun desc =>
      if 0 < desc.pointBits ∧ payload.length = 2 * desc.pointBits then
        some (pp, desc, payload.take desc.pointBits, payload.drop desc.pointBits)
      else none
  else none

private theorem checkedPublicKey_eq (x : ℕ × List Bool) :
    checkedPublicKey x = readLevelledPublicKey x.1 x.2 := by
  simp only [checkedPublicKey, readLevelledPublicKey, readFrame_eq]
  split
  · change _ = (P2.decodeActionDescription x.1 (undelimit x.2)).bind _
    cases P2.decodeActionDescription x.1 (undelimit x.2) <;> rfl
  · rfl

theorem readLevelledPublicKey_polyTime :
    ComputableInPolyTime (fun x : ℕ × List Bool => readLevelledPublicKey x.1 x.2)
      (encProd encUnary Encoding.encBits) (encSilentOption encLevelledPublicPort) := by
  let input := encProd encUnary Encoding.encBits
  let bodyInput := encProd input encRawActionDescription
  let pp (x : ℕ × List Bool) := undelimit x.2
  let payload (x : ℕ × List Bool) := dropDelimited x.2
  have hpp : ComputableInPolyTime pp input Encoding.encBits :=
    ComputableInPolyTime.undelimit.comp (snd _ _)
  have hpayload : ComputableInPolyTime payload input Encoding.encBits :=
    ComputableInPolyTime.dropDelimited.comp (snd _ _)
  have hdesc := decodeActionDescription_polyTime.comp ((fst encUnary Encoding.encBits).prod hpp)
  have hbody : ComputableInPolyTime (fun x : (ℕ × List Bool) × P2.RawActionDescription =>
      if 0 < x.2.pointBits ∧ (payload x.1).length = 2 * x.2.pointBits then
        some (pp x.1, x.2, (payload x.1).take x.2.pointBits, (payload x.1).drop x.2.pointBits)
      else none) bodyInput (encSilentOption encLevelledPublicPort) := by
    have hd := snd input encRawActionDescription
    have hfields : ComputableInPolyTime (fun d : P2.RawActionDescription => (d.order, d.pointBits, d.basePoint))
        encRawActionDescription (encProd encNat (encProd encNat Encoding.encBits)) := .of_eq fun _ => rfl
    have hwidthExtract : ComputableInPolyTime P2.RawActionDescription.pointBits encRawActionDescription encNat :=
      hfields.snd'.fst'
    have hwidth := hwidthExtract.comp hd
    have hp := hpp.comp (fst input encRawActionDescription)
    have hpl := hpayload.comp (fst input encRawActionDescription)
    have hlen := length_bits.comp hpl
    have hboundedWidth := binary_min_unary' hlen hwidth
    have htake := bitsTakeWithInput hpl hboundedWidth
    have hdrop := bitsDropWithInput hpl hboundedWidth
    have hwidth2 := binary_mul' (const 2) hwidth
    have hPos := binary_lt' (const 0) hwidth
    have hFit := ComputableInPolyTime.beq (unary_to_binary.comp hlen) hwidth2
    refine (ComputableInPolyTime.ite (bool_and' hPos hFit)
      ((optionSome encLevelledPublicPort).comp (hp.prod (hd.prod (htake.prod hdrop))))
      (const none)).of_enc_eq fun x => ?_
    have htakeEq : (payload x.1).take (min (payload x.1).length x.2.pointBits) =
        (payload x.1).take x.2.pointBits := by
      rw [Nat.min_comm]
      exact List.take_eq_take_min.symm
    have hdropEq : (payload x.1).drop (min (payload x.1).length x.2.pointBits) =
        (payload x.1).drop x.2.pointBits := by
      by_cases he : x.2.pointBits ≤ (payload x.1).length
      · rw [Nat.min_eq_right he]
      · have h := Nat.le_of_lt (Nat.lt_of_not_ge he)
        rw [Nat.min_eq_left h, List.drop_eq_nil_of_le (le_refl _), List.drop_eq_nil_of_le h]
    simp only [Function.comp_def, Bool.beq_eq_decide_eq, ← Bool.decide_and, htakeEq, hdropEq, decide_eq_true_eq]
  let body := fun (key : ℕ × List Bool) (desc : P2.RawActionDescription) =>
    if 0 < desc.pointBits ∧ (payload key).length = 2 * desc.pointBits then
      some (pp key, desc, (payload key).take desc.pointBits, (payload key).drop desc.pointBits)
    else none
  have hpass := ComputableInPolyTime.optionElimWithInput (body := body) hdesc (const none) hbody
  refine (ComputableInPolyTime.ite (frameOK_polyTime.comp (snd _ _)) hpass (const none)).of_enc_eq
    fun x => ?_
  rw [← checkedPublicKey_eq x]
  rfl

end LevelledHE.Lib.GLevelled
end
