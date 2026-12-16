module

public import LevelledHE.Defs.G.ClosedCircuit
public import LevelledHE.Lib.GInfraAlt.LevelledLiveMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

@[expose] public section

namespace LevelledHE.Lib.GCycleAlt

open G Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open Lib.GInfraAlt
open P2 (BooleanCircuit)

private theorem nandLine_operands (C : BooleanCircuit) (g : Fin C.2.size) :
    (C.2.program.lines g).code.2 =
      [((C.2.program.lines g).wires 0).toNat, ((C.2.program.lines g).wires 1).toNat] := by
  change List.ofFn (fun i : Fin 2 => ((C.2.program.lines g).wires i).toNat) = _
  simp [List.ofFn_succ]

private def coneAdd (C : BooleanCircuit) (cone : Finset (Wire C.1 C.2.size))
    (g : Fin C.2.size) : Finset (Wire C.1 C.2.size) :=
  if Wire.gate g ∈ cone then
    insert ((C.2.program.lines g).wires 0) (insert ((C.2.program.lines g).wires 1) cone)
  else cone

private def liveAppend (C : BooleanCircuit) (live : List ℕ) (g : Fin C.2.size) : List ℕ :=
  if live.contains (C.1 + g.val) then live ++ (C.2.program.lines g).code.2 else live

private theorem liveScan_mem_iff (C : BooleanCircuit) (gs : List (Fin C.2.size))
    (live : List ℕ) (cone : Finset (Wire C.1 C.2.size))
    (h : ∀ w : Wire C.1 C.2.size, w.toNat ∈ live ↔ w ∈ cone) (w : Wire C.1 C.2.size) :
    w.toNat ∈ gs.foldl (liveAppend C) live ↔ w ∈ gs.foldl (coneAdd C) cone := by
  induction gs generalizing live cone with
  | nil => exact h w
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih
    intro u
    have hg : C.1 + g.val ∈ live ↔ Wire.gate g ∈ cone := h (.gate g)
    simp only [liveAppend, coneAdd, List.contains_iff_mem, hg]
    by_cases hc : Wire.gate g ∈ cone
    · simp only [hc, ite_true, List.mem_append, nandLine_operands, List.mem_cons, List.not_mem_nil,
        or_false, h, Wire.toNat_injective.eq_iff, Finset.mem_insert]
      exact or_comm.trans or_assoc
    · simp [hc, h]

/-- The numeric backward scan marks precisely the original wires in the closed cone. -/
theorem levelledLiveWires_mem_closedOutputCone (C : BooleanCircuit) (w : Wire C.1 C.2.size) :
    w.toNat ∈ P2.levelledLiveWires C ↔ w ∈ P2.closedOutputCone C :=
  liveScan_mem_iff C _ _ _ (fun u => by
    simp only [outWire, List.mem_singleton, Finset.mem_singleton, Wire.toNat_injective.eq_iff]) w

/-- Three operation tags and the original wire numbers. Unused operands are zero. -/
abbrev ClosedGateCode := Fin 3 × ℕ × ℕ × ℕ

abbrev encClosedGateCode : ClosedGateCode ↪ List Bool :=
  encProd (encFinEnum (Fin 3)) (encProd encNat (encProd encNat encNat))

def closedGateCode : ClosedGate → ClosedGateCode
  | .initial wire => (0, wire, 0, 0)
  | .nand wire left right => (1, wire, left, right)
  | .identity wire operand => (2, wire, operand, 0)

def encClosedGate : ClosedGate ↪ List Bool :=
  (⟨closedGateCode, by
    intro a b h
    cases a <;> cases b <;> simp_all [closedGateCode]⟩ : ClosedGate ↪ ClosedGateCode).trans encClosedGateCode

private theorem initialGate_polyTime : ComputableInPolyTime ClosedGate.initial encNat encClosedGate :=
  ((const (0 : Fin 3)).prod (id'.prod (const (0, 0)))).of_enc_eq fun _ => rfl

private abbrev GateRow := ℕ × List ℕ

private abbrev encGateRow : GateRow ↪ List Bool := encProd encNat (encList encNat)

private def nandGateOfRow (r : GateRow) : ClosedGate := .nand r.1 (r.2.getD 0 0) (r.2.getD 1 0)

private theorem nandGateOfRow_polyTime : ComputableInPolyTime nandGateOfRow encGateRow encClosedGate := by
  have hv := snd encNat (encList encNat)
  have h₀ := listGetDWithInput hv (const 0) 0
  have h₁ := listGetDWithInput hv (const 1) 0
  exact ((const (1 : Fin 3)).prod ((fst encNat (encList encNat)).prod (h₀.prod h₁))).of_enc_eq fun _ => rfl

private theorem identityGate_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ => ClosedGate.identity x.1 x.2)
      (encProd encNat encNat) encClosedGate :=
  ((const (2 : Fin 3)).prod ((fst encNat encNat).prod ((snd encNat encNat).prod (const 0)))).of_enc_eq
    fun _ => rfl

private abbrev PlanInput := RawNandCode × (List Bool × List ℕ)

private abbrev encPlanInput : PlanInput ↪ List Bool :=
  encProd encRawNandCode (encProd encBits (encList encNat))

private def closedPlan (x : PlanInput) : List ClosedGate :=
  let (code, fresh, live) := x
  let initial := ((List.range code.1).filter (fun i => live.contains i && fresh[i]?.getD false)).map
    ClosedGate.initial
  let nand := ((nandGateRows code).filter (fun r => live.contains r.1)).map nandGateOfRow
  initial ++ nand ++ [.identity (code.1 + code.2.1.length) (code.2.2.getD 0 0)]

private theorem closedPlan_polyTime :
    ComputableInPolyTime closedPlan encPlanInput (encList encClosedGate) := by
  have hcode := fst encRawNandCode (encProd encBits (encList encNat))
  have hcount := hcode.fst'
  have hrows := nandGateRows_polyTime.comp hcode
  have hind := range_binary.comp hcount
  have hfirst := fst encPlanInput encNat
  have hidx := snd encPlanInput encNat
  have hmarked := contains hfirst.snd'.snd' hidx
  have hbits := (bits_encList_polyTime encBool).1.comp hfirst.snd'.fst'
  have hfresh := optionGetDWithInput (listGetElem?_binary_with hbits hidx) (const false)
  have htest : ComputableInPolyTime
      (fun x : PlanInput × ℕ => x.1.2.2.contains x.2 && x.1.2.1[x.2]?.getD false)
      (encProd encPlanInput encNat) encBool :=
    (of_finite (encIn := encProd encBool encBool) (encOut := encBool)
      (fun pair : Bool × Bool => pair.1 && pair.2)).comp (hmarked.prod hfresh)
  have hinit := (map initialGate_polyTime).comp
    (filterWithInput (test := fun (x : PlanInput) i => x.2.2.contains i && x.2.1[i]?.getD false) hind htest)
  have htestNand := contains (fst encPlanInput encGateRow).snd'.snd' (snd encPlanInput encGateRow).fst'
  have hnand := (map nandGateOfRow_polyTime).comp
    (filterWithInput (test := fun x row => x.2.2.contains row.1) hrows htestNand)
  have htotal := unary_to_binary.comp (unary_add' hcount ((length_list _).comp hcode.snd'.fst'))
  have hout := listGetDWithInput hcode.snd'.snd' (const 0) 0
  have hend := cons' (identityGate_polyTime.comp (htotal.prod hout)) (const [])
  exact listAppend' (listAppend' hinit hnand) hend

private theorem map_filter_as_filterMap {α β : Type} (f : α → β) (test : α → Bool) (l : List α) :
    (l.filter test).map f = l.filterMap (fun a => if test a then some (f a) else none) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases ha : test a <;> simp [ha, ih]

private theorem nandGateRows_circuit (C : BooleanCircuit) :
    nandGateRows (C.1, C.2.code) =
      (List.finRange C.2.size).map (fun i => (C.1 + i.val, (C.2.program.lines i).code.2)) := by
  unfold nandGateRows
  rw [C.2.length_code_fst, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  funext i
  have hlen : i.val < C.2.program.code.length := by
    rw [Program.length_code]
    exact i.isLt
  have hi := C.2.program.getD_code i (NandOp.nand, [])
  rw [List.getD_eq_getElem _ _ hlen] at hi
  simp only [Function.comp_apply, Circuit.code, List.getD_eq_getElem _ _ hlen, hi]

private theorem closedPlan_eq (C : BooleanCircuit) (fresh : List Bool) :
    closedPlan ((C.1, C.2.code), fresh, P2.levelledLiveWires C) =
      closedGates C (fun i => fresh[i.val]?.getD false) := by
  unfold closedPlan closedGates
  dsimp only
  rw [C.2.length_code_fst, rawNandCode_output, ← List.map_coe_finRange_eq_range, nandGateRows_circuit,
    map_filter_as_filterMap, map_filter_as_filterMap, List.filterMap_map, List.filterMap_map]
  simp only [outWire, P2.BooleanCircuit.size, Function.comp_apply, List.contains_iff_mem,
    Bool.and_eq_true, ← Wire.toNat_gate, ← Wire.toNat_input, levelledLiveWires_mem_closedOutputCone,
    nandGateOfRow, nandLine_operands, List.getD_cons_zero, List.getD_cons_succ]
  congr 2
  apply congrArg (fun f : Fin C.1 → Option ClosedGate => (List.finRange C.1).filterMap f)
  funext i
  simp only [show i.val ∈ P2.levelledLiveWires C ↔ Wire.input i ∈ P2.closedOutputCone C from
    levelledLiveWires_mem_closedOutputCone C (.input i)]

/-- Compute the ordered closed stages with their original wire IDs and final identity.
A missing freshness flag defaults to false. -/
theorem closedGates_polyTime :
    ComputableInPolyTime
      (fun x : BooleanCircuit × List Bool => closedGates x.1 (fun i => x.2[i.val]?.getD false))
      (encProd BooleanCircuit.enc encBits) (encList encClosedGate) := by
  have hc := fst BooleanCircuit.enc encBits
  have hf := snd BooleanCircuit.enc encBits
  have hp := closedPlan_polyTime.comp ((circuitRawNandCode_polyTime.comp hc).prod
    (hf.prod (levelledLiveWires_polyTime.comp hc)))
  exact hp.of_enc_eq fun x => congrArg (encList encClosedGate) (closedPlan_eq x.1 x.2).symm

end LevelledHE.Lib.GCycleAlt

end
