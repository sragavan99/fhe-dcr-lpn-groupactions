module

public import LevelledHE.Defs.Closed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import LevelledHE.Lib.Main.FormatTime
import LevelledHE.Lib.Efficiency.EncryptionMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! The parser for fresh and evaluated ciphertext lanes, including malformed words. -/

@[expose] public section

namespace LevelledHE.Lib.FHEMachineAlt

open Turing.MultiTapeTM ComputableInPolyTime

/-- The lane dimensions are supplied in unary and the operand as a bit word. -/
abbrev encClosedLanesInput : ℕ × ℕ × List Bool ↪ List Bool :=
  encProd encUnary (encProd encUnary encBits)

/-- Certify the exact width test and read only complete lanes for accepted lengths. -/
theorem readClosedLanes_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ × List Bool => readClosedLanes a.1 a.2.1 a.2.2)
      encClosedLanesInput (encOption (encList encNat)) := by
  have ht := fst encUnary (encProd encUnary encBits)
  have htail := snd encUnary (encProd encUnary encBits)
  have hw := unary_mul' (const 4) ht
  have hν := htail.fst'
  have hfull := unary_mul' hw hν
  have hbits := bitsTakeWithInput htail.snd' (unary_add' hfull (const 1))
  have hlen := length_bits.comp hbits
  have hbad := (hw.decide_eq' (const 0)).decide_or
    ((hν.decide_eq' (const 0)).decide_or ((hlen.decide_ne hw).decide_and (hlen.decide_ne hfull)))
  have hidx := range.comp (unary_div' hlen hw)
  have hin := fst encClosedLanesInput encUnary
  have hi := snd encClosedLanesInput encUnary
  have hblock := bitsTakeWithInput
    (bitsDropWithInput (hbits.comp hin) (unary_mul' (hw.comp hin) hi)) (hw.comp hin)
  have hlanes : ComputableInPolyTime (fun a : ℕ × ℕ × List Bool =>
      let w := 4 * a.1
      let bits := a.2.2.take (w * a.2.1 + 1)
      (List.range (bits.length / w)).map (fun i => natOfBits ((bits.drop (w * i)).take w)))
      encClosedLanesInput (encList encNat) :=
    mapWithInput hidx (Main.natOfBits_polyTime.comp hblock)
  refine (ComputableInPolyTime.ite hbad (const none)
    ((optionSome (encList encNat)).comp hlanes)).of_enc_eq ?_
  intro a
  simp only [readClosedLanes, Function.comp_apply, decide_eq_true_eq]

/-- The constant representatives are binary Paillier encryptions with randomizer one. -/
theorem closedConstantLane_polyTime :
    ComputableInPolyTime (fun a : ℕ × Bool => closedConstantLane a.1 a.2)
      (encProd encNat encBool) encNat := by
  have hN := fst encNat encBool
  have hb := snd encNat encBool
  have hm := ComputableInPolyTime.ite hb
    (intBin_natCast.comp (binary_div' hN (const 2))) (const 0)
  exact (Efficiency.polyTime_encryptNat.comp (hN.prod (hm.prod (const 1)))).of_enc_eq
    (fun _ => by simp only [Function.comp_apply, Efficiency.encryptNat_eq, closedConstantLane,
      cleanBitEncrypt, Nat.cast_one])

/-- The operand format carries the two unary lane dimensions and the binary modulus. -/
abbrev encClosedInputBundle : ℕ × ℕ × ℕ × List Bool ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encNat encBits))

/-- An out-of-range representative or a malformed word gives the clean zero singleton. -/
theorem closedInputBundle_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ × ℕ × List Bool =>
      closedInputBundle a.1 a.2.1 a.2.2.1 a.2.2.2) encClosedInputBundle (encList encNat) := by
  let tail := encProd encNat encBits
  let dims := encProd encUnary tail
  let lanes := encList encNat
  have ht := fst encUnary dims
  have hrest := snd encUnary dims
  have hν := hrest.fst'
  have hN := hrest.snd'.fst'
  have hword := hrest.snd'.snd'
  have hlanes := readClosedLanes_polyTime.comp (ht.prod (hν.prod hword))
  have hclean := cons' (closedConstantLane_polyTime.comp (hN.prod (const false))) (const [])
  have hborrow := fst encClosedInputBundle lanes
  have hvalid : ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ × List Bool) × List ℕ =>
      a.2.all fun c => decide (c < a.1.2.2.1 ^ 2))
      (encProd encClosedInputBundle lanes) encBool := by
    have hlim := (binary_mul' hN hN).comp hborrow
    have hcmp := binary_lt' (snd encNat encNat) (fst encNat encNat)
    simpa only [pow_two, Function.comp_apply] using allWith hcmp hlim (snd encClosedInputBundle lanes)
  have hbody := ComputableInPolyTime.ite hvalid (snd encClosedInputBundle lanes) (hclean.comp hborrow)
  refine (optionElimWithInput (body := fun a B =>
    if B.all (fun c => decide (c < a.2.2.1 ^ 2)) then B else [closedConstantLane a.2.2.1 false])
    hlanes hclean hbody).of_enc_eq ?_
  rintro ⟨t, ν, N, word⟩
  cases h : readClosedLanes t ν word with
  | none => simp [closedInputBundle, readClosedBundle, h]
  | some B =>
    simp [closedInputBundle, readClosedBundle, h]
    split <;> rfl

end LevelledHE.Lib.FHEMachineAlt

end
