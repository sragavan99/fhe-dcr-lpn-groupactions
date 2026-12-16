module

public import LevelledHE.Defs.G.TransitionArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G TransitionArithmetic

abbrev encReversibleGates := encList ReversibleGate.enc

private abbrev encBinaryPair := encProd encNat encNat
private abbrev encBinaryTriple := encProd encNat encBinaryPair
private abbrev encOtherGates := encSum encBinaryPair encBinaryTriple

private theorem reversibleFlip : ComputableInPolyTime ReversibleGate.flip encNat ReversibleGate.enc :=
  (sumInl encNat encOtherGates).of_enc_eq fun _ => rfl

private def reversibleCnot (x : ℕ × ℕ) : ReversibleGate :=
  .cnot x.1 x.2

private theorem reversibleCnot_polyTime :
    ComputableInPolyTime reversibleCnot encBinaryPair ReversibleGate.enc :=
  ((sumInr encNat encOtherGates).comp (sumInl encBinaryPair encBinaryTriple)).of_enc_eq
    (fun _ => rfl)

private def reversibleToffoli (x : ℕ × ℕ × ℕ) : ReversibleGate :=
  .toffoli x.1 x.2.1 x.2.2

private theorem reversibleToffoli_polyTime :
    ComputableInPolyTime reversibleToffoli encBinaryTriple ReversibleGate.enc :=
  ((sumInr encNat encOtherGates).comp (sumInr encBinaryPair encBinaryTriple)).of_enc_eq
    (fun _ => rfl)

private theorem flipGate {α : Type} {input : α ↪ List Bool} {i : α → ℕ}
    (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun x => ReversibleGate.flip (i x)) input ReversibleGate.enc :=
  reversibleFlip.comp hi

private theorem cnotGate {α : Type} {input : α ↪ List Bool} {i j : α → ℕ}
    (hi : ComputableInPolyTime i input encNat) (hj : ComputableInPolyTime j input encNat) :
    ComputableInPolyTime (fun x => ReversibleGate.cnot (i x) (j x)) input ReversibleGate.enc :=
  reversibleCnot_polyTime.comp (hi.prod hj)

private theorem toffoliGate {α : Type} {input : α ↪ List Bool} {i j k : α → ℕ}
    (hi : ComputableInPolyTime i input encNat) (hj : ComputableInPolyTime j input encNat)
    (hk : ComputableInPolyTime k input encNat) :
    ComputableInPolyTime (fun x => ReversibleGate.toffoli (i x) (j x) (k x)) input ReversibleGate.enc :=
  reversibleToffoli_polyTime.comp (hi.prod (hj.prod hk))

private theorem gateCons {α : Type} {input : α ↪ List Bool} {g : α → ReversibleGate}
    {gs : α → List ReversibleGate}
    (hg : ComputableInPolyTime g input ReversibleGate.enc)
    (hgs : ComputableInPolyTime gs input encReversibleGates) :
    ComputableInPolyTime (fun x => g x :: gs x) input encReversibleGates :=
  (cons ReversibleGate.enc).comp (hg.prod hgs)

private theorem gateAppend {α : Type} {input : α ↪ List Bool} {gs hs : α → List ReversibleGate}
    (hg : ComputableInPolyTime gs input encReversibleGates)
    (hh : ComputableInPolyTime hs input encReversibleGates) :
    ComputableInPolyTime (fun x => gs x ++ hs x) input encReversibleGates :=
  (listAppend ReversibleGate.enc).comp (hg.prod hh)

private theorem orInto_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => orInto p.1 p.2.1 p.2.2) encBinaryTriple
      encReversibleGates := by
  have h := id' (encIn := encBinaryTriple)
  exact gateCons (cnotGate h.fst' h.snd'.snd') (gateCons (cnotGate h.snd'.fst' h.snd'.snd')
    (gateCons (toffoliGate h.fst' h.snd'.fst' h.snd'.snd') (const [])))

/-- Generate the reversible register-swap gates with a unary register width. -/
theorem swapRegisters_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => swapRegisters x.1 x.2.1 x.2.2)
      (encProd encUnary (encProd encNat encNat)) encReversibleGates := by
  have h := fst encBinaryPair encUnary
  have hi := unary_to_binary.comp (snd encBinaryPair encUnary)
  have hl := binary_add' h.fst' hi
  have hr := binary_add' h.snd' hi
  exact flatMapWith (gateCons (cnotGate hl hr) (gateCons (cnotGate hr hl)
    (gateCons (cnotGate hl hr) (const [])))) (snd encUnary encBinaryPair)
    (range.comp (fst encUnary encBinaryPair))

private theorem comparePrefixes_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ => comparePrefixes x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd encUnary encBinaryTriple) encReversibleGates := by
  have h := fst encBinaryTriple encUnary
  have hi := unary_to_binary.comp (snd encBinaryTriple encUnary)
  have hbit := binary_add' h.fst' hi
  have hprior := binary_add' h.snd'.snd' hi
  have hnext := binary_add' hprior (const 1)
  have htest := binary_testBit_binary h.snd'.fst' hi
  have hcase := ite' htest (orInto_polyTime.comp (hbit.prod (hprior.prod hnext)))
    (gateCons (toffoliGate hbit hprior hnext) (const []))
  have hblock := gateCons (flipGate hbit) (gateAppend hcase (gateCons (flipGate hbit) (const [])))
  exact flatMapWith hblock (snd encUnary encBinaryTriple) (range.comp (fst encUnary encBinaryTriple))

private abbrev encXorLessThan := encProd encUnary (encProd encNat encBinaryTriple)

private theorem xorLessThan_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => xorLessThan x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      encXorLessThan encReversibleGates := by
  have h := id' (encIn := encXorLessThan)
  have hpre := comparePrefixes_polyTime.comp
    (h.fst'.prod (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod h.snd'.snd'.snd'.fst')))
  have hcmp := binary_le' (binary_two_pow.comp h.fst') h.snd'.snd'.fst'
  refine (ite' hcmp (gateCons (flipGate h.snd'.snd'.snd'.snd') (const []))
    (gateAppend hpre (gateCons
      (cnotGate (binary_add' h.snd'.snd'.snd'.fst' (unary_to_binary.comp h.fst')) h.snd'.snd'.snd'.snd')
      ((listReverse ReversibleGate.enc).comp hpre)))).of_enc_eq ?_
  intro x
  simp only [xorLessThan, Function.comp_apply, decide_eq_true_eq, List.append_assoc, List.singleton_append]

/-- Generate the actor comparison in its local register order. -/
theorem actorComparison_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ => (actorComparison x.1 x.2).gates)
      (encProd encUnary encNat) encReversibleGates := by
  have h := id' (encIn := encProd encUnary encNat)
  have hb := unary_to_binary.comp h.fst'
  exact xorLessThan_polyTime.comp
    (h.fst'.prod ((const 0).prod (h.snd'.prod ((binary_add' hb (const 1)).prod hb))))

private theorem carries_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ => carries x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd encUnary encBinaryTriple) encReversibleGates := by
  have h := fst encBinaryTriple encUnary
  have hi := unary_to_binary.comp (snd encBinaryTriple encUnary)
  have hbit := binary_add' h.fst' hi
  have hprior := binary_add' h.snd'.snd' hi
  have hnext := binary_add' hprior (const 1)
  have htest := binary_testBit_binary h.snd'.fst' hi
  have hcase := ite' htest (orInto_polyTime.comp (hbit.prod (hprior.prod hnext)))
    (gateCons (toffoliGate hbit hprior hnext) (const []))
  exact flatMapWith hcase (snd encUnary encBinaryTriple) (range.comp (fst encUnary encBinaryTriple))

private def copyModularSum (input output plusCarry wrapCarry add wrap offset wrapConstant i : ℕ) :
    List ReversibleGate :=
  let target := output + i
  [.cnot (input + i) target, .toffoli add (plusCarry + i) target,
    .toffoli wrap (wrapCarry + i) target] ++
    (if offset.testBit i then [.cnot add target] else []) ++
    (if wrapConstant.testBit i then [.cnot wrap target] else [])

private abbrev CopyFields := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev encCopyFields : CopyFields ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat (encProd encNat (encProd encNat
    (encProd encNat encBinaryPair)))))

private theorem copyModularSum_polyTime :
    ComputableInPolyTime (fun x : CopyFields × ℕ => copyModularSum x.1.1 x.1.2.1 x.1.2.2.1
      x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1 x.1.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2 x.2)
      (encProd encCopyFields encUnary) encReversibleGates := by
  have hi := unary_to_binary.comp (snd encCopyFields encUnary)
  have h := fst encCopyFields encUnary
  have hp := h.snd'.snd'
  have ha := hp.snd'.snd'
  have hc := ha.snd'.snd'
  have ht := binary_add' h.snd'.fst' hi
  have hplus := ite' (binary_testBit_binary hc.fst' hi)
    (gateCons (cnotGate ha.fst' ht) (const [])) (const [])
  have hwrap := ite' (binary_testBit_binary hc.snd' hi)
    (gateCons (cnotGate ha.snd'.fst' ht) (const [])) (const [])
  exact gateAppend
    (gateAppend (gateCons (cnotGate (binary_add' h.fst' hi) ht)
      (gateCons (toffoliGate ha.fst' (binary_add' hp.fst' hi) ht)
        (gateCons (toffoliGate ha.snd'.fst' (binary_add' hp.snd'.fst' hi) ht) (const []))))
      hplus) hwrap

private abbrev AddFields := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev encAddFields : AddFields ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd encNat encBinaryTriple))

private theorem xorModularAddition_polyTime :
    ComputableInPolyTime (fun x : AddFields =>
      xorModularAddition x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      encAddFields encReversibleGates := by
  have h := id' (encIn := encAddFields)
  have horder := h.snd'.fst'
  have hoff := h.snd'.snd'.fst'
  have hin := h.snd'.snd'.snd'.fst'
  have hout := h.snd'.snd'.snd'.snd'.fst'
  have hwork := h.snd'.snd'.snd'.snd'.snd'
  have hcut := binary_sub' horder hoff
  have hwrapConst := binary_sub' (binary_two_pow.comp h.fst') hcut
  have hblock := binary_add' (unary_to_binary.comp h.fst') (const 1)
  have hplusCarry := binary_add' hwork hblock
  have hwrapCarry := binary_add' hplusCarry hblock
  have hvalid := binary_add' hwrapCarry hblock
  have hbelow := binary_add' hvalid (const 1)
  have hactive := binary_add' hbelow (const 1)
  have hadd := binary_add' hactive (const 1)
  have hwrap := binary_add' hadd (const 1)
  have hcmp1 := xorLessThan_polyTime.comp
    (h.fst'.prod (hin.prod (horder.prod (hwork.prod hvalid))))
  have hcmp2 := xorLessThan_polyTime.comp
    (h.fst'.prod (hin.prod (hcut.prod (hwork.prod hbelow))))
  have hflags := gateCons (toffoliGate (const 0) hvalid hactive)
    (gateCons (toffoliGate hactive hbelow hadd)
      (gateCons (flipGate hbelow) (gateCons (toffoliGate hactive hbelow hwrap)
        (gateCons (flipGate hbelow) (const [])))))
  have hcarry1 := carries_polyTime.comp (h.fst'.prod (hin.prod (hoff.prod hplusCarry)))
  have hcarry2 := carries_polyTime.comp (h.fst'.prod (hin.prod (hwrapConst.prod hwrapCarry)))
  have hcompute := gateAppend (gateAppend (gateAppend (gateAppend hcmp1 hcmp2) hflags) hcarry1) hcarry2
  have hcopy := flatMapWith copyModularSum_polyTime
    (hin.prod (hout.prod (hplusCarry.prod (hwrapCarry.prod (hadd.prod (hwrap.prod (hoff.prod hwrapConst)))))))
    (range.comp h.fst')
  exact (gateAppend (gateAppend hcompute hcopy) ((listReverse ReversibleGate.enc).comp hcompute)).of_enc_eq
    (fun x => congrArg encReversibleGates (by simp only [xorModularAddition, copyModularSum,
      Function.comp_apply]))

/-- Generate the reversible controlled-translation code with a unary group width. -/
theorem controlledTranslation_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => (controlledTranslation x.1 x.2.1 x.2.2).gates)
      (encProd encUnary (encProd encNat encNat)) encReversibleGates := by
  have x := id' (encIn := encProd encUnary encBinaryPair)
  have hb := unary_to_binary.comp x.fst'
  have ho := x.snd'.fst'
  have hr := binary_mod' x.snd'.snd' ho
  have hf := binary_mod' (binary_sub' ho hr) ho
  have hw := binary_add' (const 1) (binary_mul' (const 2) hb)
  have hd := binary_add' (const 1) hb
  have hfor := xorModularAddition_polyTime.comp
    (x.fst'.prod (ho.prod (hf.prod ((const 1).prod (hd.prod hw)))))
  have hrev := xorModularAddition_polyTime.comp
    (x.fst'.prod (ho.prod (hr.prod ((const 1).prod (hd.prod hw)))))
  have hswap := swapRegisters_polyTime.comp (x.fst'.prod ((const 1).prod hd))
  exact gateAppend (gateAppend hfor hswap) hrev

end LevelledHE.Lib.GSetupAlt
end
