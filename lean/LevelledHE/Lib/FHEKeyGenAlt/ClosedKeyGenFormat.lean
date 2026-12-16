module

public import LevelledHE.Defs.Closed
public import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.Efficiency.CoinPreparation
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog

/-! Deterministic formatting of the closed KeyGen output. -/

@[expose] public section

namespace LevelledHE.Lib.FHEKeyGenAlt

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev FieldRows := List (List ℕ) × List ℕ
private abbrev encFieldRows : FieldRows ↪ List Bool :=
  encProd (encList (encList encNat)) (encList encNat)
private abbrev FieldData := ℕ × FieldRows
private abbrev encFieldData : FieldData ↪ List Bool :=
  encProd encNat encFieldRows
private abbrev TransitionWordInput := ℕ × TransitionData
private abbrev encTransitionWordInput : TransitionWordInput ↪ List Bool :=
  encProd encUnary encTransitionData

private theorem fieldWord_polyTime :
    ComputableInPolyTime
      (fun a : FieldData => (a.2.1.flatten ++ a.2.2).flatMap (writeBits (Nat.clog 2 a.1)))
      encFieldData encBits := by
  have hr := fst encNat encFieldRows
  have hrow := snd encNat encFieldRows
  have hentries := (listAppend encNat).comp (((flatten encNat).comp hrow.fst').prod hrow.snd')
  have hw := binary_clog_two.comp (hr.comp (fst encFieldData encNat))
  exact flatMapToBitsWithInput hentries (Main.writeBits_polyTime hw (snd encFieldData encNat))

set_option maxHeartbeats 1000000 in
/-- The fixed-width ordinary transition word is serialized from the standard public data. -/
theorem closedTransitionWord_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun a : ℕ × TransitionData => encClosedTransitionData (S.tp a.1) a.2)
      (encProd encUnary encTransitionData) encBits := by
  have hl := fst encUnary encTransitionData
  have hd := snd encUnary encTransitionData
  have hfieldsEq (n : ℕ) : rList (S.tp n) = (S.paramTable n).Rlist := by
    simpa only [LevelledSetup.paramTable] using Efficiency.rList_tp_eq S n
  have hs : ComputableInPolyTime (fun n => rList (S.tp n)) encUnary (encList encNat) :=
    (encParamTable_Rlist_polyTime htable).of_enc_eq
      (fun n => congrArg (encList encNat) (hfieldsEq n))
  have hfields := (zip encNat encFieldRows).comp ((hs.comp hl).prod
    ((zip (encList (encList encNat)) (encList encNat)).comp
      ((encTransitionData_A_polyTime hd).prod (encTransitionData_y_polyTime hd))))
  have hw := unary_mul' (const 4) ((Efficiency.unary_t_at_lambda S htable).comp hl)
  have hm := encTransitionData_monomials_polyTime hd
  have hwords := flatMapToBitsWithInput
    (f := fun (_ : TransitionWordInput) x =>
      ((x : FieldData).2.1.flatten ++ x.2.2).flatMap (writeBits (Nat.clog 2 x.1)))
    hfields (fieldWord_polyTime.comp (snd encTransitionWordInput encFieldData))
  have hmon := flatMapToBitsWithInput
    (f := fun (a : TransitionWordInput) m => writeBits (4 * (S.prm a.1).t) m) hm
    (Main.writeBits_polyTime (hw.comp (fst encTransitionWordInput encNat))
      (snd encTransitionWordInput encNat))
  exact bitsAppend (bitsAppend (Main.writeBits_polyTime hw (encTransitionData_N_polyTime hd))
    hwords) hmon

abbrev FactorInput := ℕ × (ℕ × ℕ)
abbrev encFactorInput : FactorInput ↪ List Bool := encProd encUnary (encProd encNat encNat)
abbrev OrdinaryWordInput := FactorInput × TransitionData
abbrev encOrdinaryWordInput : OrdinaryWordInput ↪ List Bool :=
  encProd encFactorInput encTransitionData

/-- The two words on the successful prime-draw branch, before inserting the setup guard. -/
noncomputable def ordinaryKeyWords (S : LevelledSetup) (a : OrdinaryWordInput) :
    List Bool × List Bool :=
  let t := (S.prm a.1.1).t
  let p := a.1.2.1
  let q := a.1.2.2
  (writeBits (4 * t) (p * q) ++ encClosedTransitionData (S.tp a.1.1) a.2,
    writeBits t p ++ writeBits t q)

theorem ordinaryKeyWords_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (ordinaryKeyWords S) encOrdinaryWordInput (encProd encBits encBits) := by
  have ha := fst encFactorInput encTransitionData
  have hd := snd encFactorInput encTransitionData
  have hl := ha.fst'
  have hp := ha.snd'.fst'
  have hq := ha.snd'.snd'
  have ht := (Efficiency.unary_t_at_lambda S htable).comp hl
  have hw := unary_mul' (const 4) ht
  have hmod := Main.writeBits_polyTime hw (binary_mul' hp hq)
  have htrans := (closedTransitionWord_polyTime S htable).comp (hl.prod hd)
  exact (bitsAppend hmod htrans).prod
    (bitsAppend (Main.writeBits_polyTime ht hp) (Main.writeBits_polyTime ht hq))

/-- The two words on capped prime-sampler exhaustion, with both factors and the modulus zero. -/
noncomputable def dummyKeyWords (S : LevelledSetup) (n : ℕ) : List Bool × List Bool :=
  let t := (S.prm n).t
  (writeBits (4 * t) 0 ++ [false], writeBits t 0 ++ writeBits t 0)

theorem dummyKeyWords_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (dummyKeyWords S) encUnary (encProd encBits encBits) := by
  have ht := Efficiency.unary_t_at_lambda S htable
  have hw := unary_mul' (const 4) ht
  have hs := Main.writeBits_polyTime ht (const 0)
  exact (bitsAppend (Main.writeBits_polyTime hw (const 0)) (const [false])).prod
    (bitsAppend hs hs)

end LevelledHE.Lib.FHEKeyGenAlt

end
