module

public import LevelledHE.Defs.Closed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import LevelledHE.Lib.FHEMachineAlt.ClosedLanes
import LevelledHE.Lib.Efficiency.Enc
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Data.List.GetD

/-! Deterministic input and output operations for the closed Eval machine. -/

@[expose] public section

namespace LevelledHE.Lib.FHEEvalFormatAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

abbrev ClosedOperandsInput := ℕ × ℕ × ℕ × ℕ × List (List Bool)

/-- The arity, bit size, and bundle size are unary. The modulus is binary. -/
abbrev encClosedOperandsInput : ClosedOperandsInput ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encNat (encList encBits))))

/-- Decode exactly the declared arity, using the empty word at missing operand positions. -/
theorem closedOperands_polyTime :
    ComputableInPolyTime
      (fun a : ClosedOperandsInput => (List.range a.1).map fun i =>
        closedInputBundle a.2.1 a.2.2.1 a.2.2.2.1 (a.2.2.2.2.getD i []))
      encClosedOperandsInput (encList (encList encNat)) := by
  let tail := encProd encUnary (encProd encUnary (encProd encNat (encList encBits)))
  have harity := fst encUnary tail
  have hargs := (snd encUnary tail).comp (fst encClosedOperandsInput encUnary)
  have hi := snd encClosedOperandsInput encUnary
  have hword := listGetDWithInput hargs.snd'.snd'.snd' hi []
  have hbundle : ComputableInPolyTime
      (fun p : ClosedOperandsInput × ℕ => closedInputBundle p.1.2.1 p.1.2.2.1 p.1.2.2.2.1
        (p.1.2.2.2.2.getD p.2 []))
      (encProd encClosedOperandsInput encUnary) (encList encNat) :=
    FHEMachineAlt.closedInputBundle_polyTime.comp
      (hargs.fst'.prod (hargs.snd'.fst'.prod (hargs.snd'.snd'.fst'.prod hword)))
  exact mapWithInput (f := fun a i =>
    closedInputBundle a.2.1 a.2.2.1 a.2.2.2.1 (a.2.2.2.2.getD i []))
    (range.comp harity) hbundle

/-- Serialize the output bundle in one `4t`-bit block per lane. -/
theorem closedOutputWord_polyTime :
    ComputableInPolyTime (fun a : ℕ × List ℕ => a.2.flatMap (writeBits (4 * a.1)))
      (encProd encUnary (encList encNat)) encBits := by
  let ei := encProd encUnary (encList encNat)
  have hw := unary_mul' (const 4) (fst encUnary (encList encNat))
  have hwrite := Efficiency.polyTime_writeBits (hw.comp (fst ei encNat)) (snd ei encNat)
  exact flatMapToBitsWithInput (f := fun a c => writeBits (4 * a.1) c)
    (snd encUnary (encList encNat)) hwrite

/-- Internal lane count when the pruned program contains `g` NAND gates before the appended gate. -/
theorem closedOuterLaneCount_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ => nuL a.1 (closedLaneIndex (a.2 + 1)))
      (encProd encUnary encUnary) encUnary := by
  have hlam := fst encUnary encUnary
  have hg := snd encUnary encUnary
  have hindex := (unary_clog_const 2).comp (unary_add' (unary_add' hg (const 1)) (const 1))
  have hv := (unary_pow 2).comp (Efficiency.unary_logLam.comp hlam)
  exact unary_pow_clog_const (unary_mul' (const 4096) (unary_add' (unary_add' hindex hv) (const 1))) 2 2

/-- The final lane count depends only on the unary security parameter. -/
theorem closedFinalLaneCount_polyTime (S : LevelledSetup) :
    ComputableInPolyTime (fun lam => (S.prm lam).nu) encUnary encUnary :=
  unary_pow_clog_const (unary_mul' (const 4096)
    (unary_add' ((unary_pow 2).comp Efficiency.unary_logLam) (const 1))) 2 2

/-- Evaluate a Boolean circuit on the heads of its input words and return its single output bit. -/
theorem closedClearWord_polyTime :
    ComputableInPolyTime
      (fun a : (Σ m, Circuit Boolean.signature m 1) × List (List Bool) =>
        [a.1.2.eval Boolean.interpretation (fun i => (a.2.getD i []).headD false) 0])
      (encProd (Boolean.encCircuit 1) (encList encBits)) encBits := by
  let encC := Boolean.encCircuit 1
  let encCs := encList encBits
  have hheads := listToBits.comp
    ((ComputableInPolyTime.map (bitsHeadDWithInput id' (const false))).comp (snd encC encCs))
  have heval := Boolean.computableInPolyTime_evalCircuit (fst encC encCs) hheads
  refine (bitsCons heval (const [])).of_enc_eq fun a => ?_
  have hin : BitString.ofList a.1.1 (a.2.map fun c => c.headD false) =
      (fun i : Fin a.1.1 => (a.2.getD i []).headD false) := by
    funext i
    exact List.getD_map (l := a.2) (d := []) (n := i.val) (fun c => c.headD false)
  change encBits [a.1.2.eval Boolean.interpretation (fun i => (a.2.getD i []).headD false) 0] =
    encBits [a.1.2.eval Boolean.interpretation
      (BitString.ofList a.1.1 (a.2.map fun c => c.headD false)) 0]
  rw [hin]

/-- The dummy evaluation path writes a full bundle of zero bits. -/
theorem closedDummyWord_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ => List.replicate (4 * a.1 * a.2) false)
      (encProd encUnary encUnary) encBits :=
  Main.zeros_polyTime (unary_mul' (unary_mul' (const 4) (fst encUnary encUnary))
    (snd encUnary encUnary))

end LevelledHE.Lib.FHEEvalFormatAlt

end
