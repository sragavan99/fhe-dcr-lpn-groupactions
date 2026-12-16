module

public import LevelledHE.Lib.GInfraAlt.NandCircuitDecode
public import LevelledHE.Defs.P2.LevelledCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! # Scan the NAND circuit's output cone in reverse gate order -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open P2 (BooleanCircuit)

theorem circuitRawNandCode_polyTime :
    ComputableInPolyTime (fun C : BooleanCircuit => (C.1, C.2.code)) BooleanCircuit.enc encRawNandCode :=
  .of_eq fun _ => rfl

theorem rawNandCode_size_eq (C : BooleanCircuit) : C.2.code.1.length = C.2.size :=
  C.2.length_code_fst

theorem rawNandCode_output (C : BooleanCircuit) : C.2.code.2.getD 0 0 = (outWire C.2).toNat := by
  simp [Circuit.code, outWire]

/-- The gate list with each row's output wire number. -/
def nandGateRows (x : RawNandCode) : List (ℕ × List ℕ) :=
  (List.range x.2.1.length).map fun i => (x.1 + i, (x.2.1.getD i (.nand, [])).2)

abbrev encGateRows := encList (encProd encNat (encList encNat))

theorem nandGateRows_polyTime :
    ComputableInPolyTime nandGateRows encRawNandCode encGateRows := by
  have hx := fst encRawNandCode encUnary
  have hi := snd encRawNandCode encUnary
  have hn := unary_to_binary.comp (unary_add' hx.fst' hi)
  have hargs := (listGetDWithInput hx.snd'.fst' hi (.nand, [])).snd'
  have hrange := range.comp (length_list' (snd encUnary (Circuit.encCode encNandOp)).fst')
  exact mapWithInput (f := fun x i => (x.1 + i, (x.2.1.getD i (.nand, [])).2))
    hrange (hn.prod hargs)

private def addLiveOperands (live : List ℕ) (gate : ℕ × List ℕ) : List ℕ :=
  if live.contains gate.1 then live ++ gate.2 else live

private abbrev encGateRow := encProd encNat (encList encNat)

private theorem addLiveOperands_polyTime :
    ComputableInPolyTime (fun x : (Bool × List ℕ) × (ℕ × List ℕ) =>
      addLiveOperands x.1.2 x.2)
      (encProd (encProd encBool (encList encNat)) encGateRow) (encList encNat) := by
  have hargs := (snd (encProd encBool (encList encNat)) encGateRow).snd'
  have hwire := (snd (encProd encBool (encList encNat)) encGateRow).fst'
  have hlive := (fst (encProd encBool (encList encNat)) encGateRow).snd'
  exact (contains hlive hwire).ite' (listAppend' hlive hargs) hlive

/-- The exact list produced by the backward scan, including repeated live wire numbers. -/
@[no_expose] def rawNandLiveWires (x : RawNandCode) : List ℕ :=
  (nandGateRows x).reverse.foldl addLiveOperands [x.2.2.getD 0 0]

theorem rawNandLiveWires_polyTime :
    ComputableInPolyTime rawNandLiveWires encRawNandCode (encList encNat) := by
  have hlist := (listReverse encGateRow).comp nandGateRows_polyTime
  have houtput := listGetDWithInput (snd encUnary (Circuit.encCode encNandOp)).snd' (const 0) 0
  have hinit := cons' houtput (const [])
  let growth : RawNandCode → ℕ := fun x => (encGateRows (nandGateRows x)).length
  refine foldlWith_of_bounded_growth (step := fun (_ : Bool) => addLiveOperands) (const false)
    hlist hinit addLiveOperands_polyTime (growth := growth) nandGateRows_polyTime.polyBounded_length ?_
  intro x state gate hgate
  have hs := length_le_encList_of_mem encGateRow (List.mem_reverse.mp hgate)
  simp only [encGateRow, Cslib.Encoding.length_encProd] at hs
  unfold addLiveOperands growth encGateRows
  split
  · rw [encList_append, List.length_append]
    omega
  · omega

theorem nandGateRows_code (C : BooleanCircuit) :
    nandGateRows (C.1, C.2.code) =
      (List.finRange C.2.size).map fun i => (C.1 + i.val, (C.2.program.lines i).code.2) := by
  unfold nandGateRows
  rw [C.2.length_code_fst, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  funext i
  have hlen' : i.val < C.2.program.code.length := by
    rw [Program.length_code]
    exact i.isLt
  have hi := C.2.program.getD_code i (NandOp.nand, [])
  rw [List.getD_eq_getElem _ _ hlen'] at hi
  simp only [Function.comp_apply, Circuit.code, List.getD_eq_getElem _ _ hlen', hi]

theorem rawNandLiveWires_eq (C : BooleanCircuit) :
    rawNandLiveWires (C.1, C.2.code) = P2.levelledLiveWires C := by
  rw [rawNandLiveWires, nandGateRows_code, rawNandCode_output, ← List.map_reverse, List.foldl_map]
  rfl

theorem levelledLiveWires_polyTime :
    ComputableInPolyTime P2.levelledLiveWires BooleanCircuit.enc (encList encNat) :=
  (rawNandLiveWires_polyTime.comp circuitRawNandCode_polyTime).of_enc_eq fun C =>
    congrArg (encList encNat) (rawNandLiveWires_eq C).symm

end LevelledHE.Lib.GInfraAlt

end
