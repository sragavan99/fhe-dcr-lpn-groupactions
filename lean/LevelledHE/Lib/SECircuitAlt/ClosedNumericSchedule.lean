module

public import LevelledHE.Defs.SE.ClosedCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.List.GetD

@[expose] public section

namespace LevelledHE.Lib.SECircuitAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (length_encProd)

abbrev ClosedNumericGate := ℕ × Bool × List ℕ
abbrev encClosedNumericGate : ClosedNumericGate ↪ List Bool :=
  encProd encUnary (encProd encBool (encList encNat))

private abbrev PackedCircuit := Σ m, SE.SchemeCircuit m
private abbrev RawGate := SE.SchemeGate × List ℕ
private abbrev encRawGate : RawGate ↪ List Bool := Circuit.encGate SE.encSchemeGate
private abbrev RawCircuit := ℕ × List RawGate × List ℕ
private abbrev encRawCircuit : RawCircuit ↪ List Bool :=
  encProd encUnary (Circuit.encCode SE.encSchemeGate)

private abbrev IndexedGate := ℕ × ℕ × RawGate
private abbrev encIndexedGate : IndexedGate ↪ List Bool :=
  encProd encUnary (encProd encNat encRawGate)

private def indexedGate (a : RawCircuit) (g : ℕ) : IndexedGate :=
  (g, a.1 + g, a.2.1.getD g (.const false, []))

private theorem indexedGate_polyTime :
    ComputableInPolyTime (fun a : RawCircuit × ℕ => indexedGate a.1 a.2)
      (encProd encRawCircuit encUnary) encIndexedGate := by
  have h := id' (encIn := encProd encRawCircuit encUnary)
  have hwire := unary_to_binary.comp (unary_add' h.fst'.fst' h.snd')
  exact h.snd'.prod (hwire.prod (listGetDWithInput h.fst'.snd'.fst' h.snd' (.const false, [])))

private def indexedGates (a : RawCircuit) : List IndexedGate :=
  (List.range a.2.1.length).map (indexedGate a)

private theorem indexedGates_polyTime :
    ComputableInPolyTime indexedGates encRawCircuit (encList encIndexedGate) := by
  have h := id' (encIn := encRawCircuit)
  exact mapWithInput (range.comp (length_list' h.snd'.fst')) indexedGate_polyTime

private def coneStep (needed : List ℕ) (g : IndexedGate) : List ℕ :=
  if g.2.1 ∈ needed then g.2.2.2 ++ needed else needed

private theorem coneStep_polyTime :
    ComputableInPolyTime (fun a : List ℕ × IndexedGate => coneStep a.1 a.2)
      (encProd (encList encNat) encIndexedGate) (encList encNat) := by
  have h := id' (encIn := encProd (encList encNat) encIndexedGate)
  refine ((decide_mem h.fst' h.snd'.snd'.fst').ite
    (listAppend' h.snd'.snd'.snd'.snd' h.fst') h.fst').of_enc_eq (fun _ => ?_)
  simp only [coneStep, decide_eq_true_eq]

private abbrev ConeInput := ℕ × List IndexedGate
private abbrev encConeInput : ConeInput ↪ List Bool := encProd encNat (encList encIndexedGate)

private def outputCone (a : ConeInput) : List ℕ :=
  a.2.reverse.foldl coneStep [a.1]

private theorem outputCone_polyTime :
    ComputableInPolyTime outputCone encConeInput (encList encNat) := by
  have h := id' (encIn := encConeInput)
  let hlist := (listReverse encIndexedGate).comp h.snd'
  have hstep := coneStep_polyTime.comp ((fst (encProd encConeInput (encList encNat)) encIndexedGate).snd'.prod
    (snd (encProd encConeInput (encList encNat)) encIndexedGate))
  refine foldlWithInput_of_bounded_growth
    (list := fun a : ConeInput => a.2.reverse) (init := fun a => [a.1])
    (step := fun _ acc g => coneStep acc g)
    (cons' h.fst' (const [])) ⟨hlist, hstep, inferInstance, inferInstance⟩
    (growth := fun a => (encList encIndexedGate a.2.reverse).length)
    ⟨hlist.polyBounded_length, ?_⟩
  intro a acc g hg
  have hentry := SizedListEncoding.length_elem_le (encA := encIndexedGate)
    (encL := encList encIndexedGate) _ g hg
  have hoperands :
      (encList encNat g.2.2.2).length ≤ (encIndexedGate g).length := by
    rcases g with ⟨idx, wire, op, args⟩
    change (encList encNat args).length ≤
      (encProd encUnary (encProd encNat (encProd SE.encSchemeGate (encList encNat)))
        (idx, wire, op, args)).length
    simp only [length_encProd]
    omega
  unfold coneStep
  split
  · simp only [encList_append, List.length_append]
    omega
  · omega

private def isLiveOperation : SE.SchemeGate → Bool
  | .nand | .ident => true
  | .const _ => false

private def isNand : SE.SchemeGate → Bool
  | .nand => true
  | _ => false

private theorem isLiveOperation_polyTime :
    ComputableInPolyTime isLiveOperation SE.encSchemeGate encBool := by
  have hw : ComputableInPolyTime (fun g => SE.encSchemeGate g) SE.encSchemeGate encBits :=
    .of_eq (fun _ => rfl)
  refine (bool_not.comp (((headD (encA := encBool) (encL := encBits) false).comp hw))).of_enc_eq (fun g => ?_)
  cases g <;> rfl

private theorem isNand_polyTime :
    ComputableInPolyTime isNand SE.encSchemeGate encBool :=
  (id' (encIn := SE.encSchemeGate)).decide_eq' (const .nand) |>.of_enc_eq (fun g => by cases g <;> rfl)

private def numericEntry (g : IndexedGate) : ClosedNumericGate :=
  (g.1, isNand g.2.2.1, g.2.2.2)

private theorem numericEntry_polyTime :
    ComputableInPolyTime numericEntry encIndexedGate encClosedNumericGate := by
  have h := id' (encIn := encIndexedGate)
  exact h.fst'.prod ((isNand_polyTime.comp h.snd'.snd'.fst').prod h.snd'.snd'.snd')

private def liveGates (a : ConeInput) : List IndexedGate :=
  a.2.filter (fun g => decide (g.2.1 ∈ outputCone a) && isLiveOperation g.2.2.1)

private theorem liveGates_polyTime :
    ComputableInPolyTime liveGates encConeInput (encList encIndexedGate) := by
  have h := id' (encIn := encProd encConeInput encIndexedGate)
  exact filterWithInput (snd encNat (encList encIndexedGate))
    (bool_and' (decide_mem (outputCone_polyTime.comp h.fst') h.snd'.snd'.fst')
      (isLiveOperation_polyTime.comp h.snd'.snd'.snd'.fst'))

private def coneInput (C : PackedCircuit) : ConeInput :=
  (C.2.code.2.getD 0 0, indexedGates (C.1, C.2.code))

private theorem coneInput_polyTime :
    ComputableInPolyTime coneInput SE.encSchemeCircuit encConeInput := by
  have hc : ComputableInPolyTime (fun C : PackedCircuit => (C.1, C.2.code))
      SE.encSchemeCircuit encRawCircuit := .of_eq (fun _ => rfl)
  exact (listGetDWithInput hc.snd'.snd' (const 0) 0).prod (indexedGates_polyTime.comp hc)

/-- Mark the output cone by visiting gates in reverse order, then emit live NAND and
identity gates in their original order using numeric wire addresses. -/
@[no_expose] def closedNumericSchedule (C : Σ m, SE.SchemeCircuit m) : List ClosedNumericGate :=
  (liveGates (coneInput C)).map numericEntry

theorem closedNumericSchedule_polyTime :
    ComputableInPolyTime closedNumericSchedule SE.encSchemeCircuit (encList encClosedNumericGate) :=
  (ComputableInPolyTime.map numericEntry_polyTime).comp (liveGates_polyTime.comp coneInput_polyTime)

private theorem indexedGate_code {m : ℕ} (C : SE.SchemeCircuit m) (g : Fin C.size) :
    indexedGate (m, C.code) g = (g.val, m + g.val, (C.program.lines g).code) := by
  unfold indexedGate
  rw [Circuit.code, Program.getD_code C.program g]

private theorem coneInput_code {m : ℕ} (C : SE.SchemeCircuit m) :
    coneInput ⟨m, C⟩ =
      ((C.outputs 0).toNat, (List.finRange C.size).map fun g =>
        (g.val, (Wire.gate g : Wire m C.size).toNat, (C.program.lines g).code)) := by
  unfold coneInput indexedGates
  have hout : C.code.2.getD 0 0 = (C.outputs 0).toNat := by
    change (List.ofFn (fun i => (C.outputs i).toNat)).getD 0 0 = _
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rfl
  rw [hout, Circuit.length_code_fst, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  exact List.map_congr_left (fun g _ => indexedGate_code C g)

private theorem mem_map_toNat {m n : ℕ} {w : Wire m n} {ws : List (Wire m n)} :
    w.toNat ∈ ws.map Wire.toNat ↔ w ∈ ws := by
  simp [List.mem_map, Wire.toNat_injective.eq_iff]

private theorem outputCone_code {m : ℕ} (C : SE.SchemeCircuit m) (gs : List (Fin C.size)) :
    outputCone ((C.outputs 0).toNat, gs.map fun g =>
      (g.val, (Wire.gate g : Wire m C.size).toNat, (C.program.lines g).code)) =
    (gs.foldr (fun g wires => if Wire.gate g ∈ wires then
      List.ofFn (C.program.lines g).wires ++ wires else wires)
      [C.outputs 0]).map Wire.toNat := by
  rw [outputCone, List.foldl_reverse, List.foldr_map]
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldr_cons] at *
    rw [ih, coneStep]
    simp only [mem_map_toNat]
    split
    · simp only [Line.code, List.map_append, List.map_ofFn, Function.comp_def]
    · rfl

/-- The numeric traversal visits the same live gates, with the same operands and order,
as the frozen typed schedule. -/
theorem closedNumericSchedule_eq {m : ℕ} (C : SE.SchemeCircuit m) :
    closedNumericSchedule ⟨m, C⟩ = (SE.closedSchedule C).map (fun a =>
      (a.1.val, (match a.2.1 with | .nand => true | .ident => false), a.2.2.map Wire.toNat)) := by
  unfold closedNumericSchedule liveGates SE.closedSchedule
  rw [coneInput_code, outputCone_code, List.filter_map, List.map_map, ← List.filterMap_eq_filter,
    List.map_filterMap, List.map_filterMap]
  apply congrArg (fun f => (List.finRange C.size).filterMap f)
  funext g
  simp only [Function.comp_apply, mem_map_toNat]
  split
  · rename_i hg
    generalize hline : C.program.lines g = line
    have hcode := congrArg Line.code hline
    simp only [Option.guard, hcode]
    rcases line with ⟨op, wires⟩
    cases op <;> simp only [Line.code_fst, isLiveOperation, hg, decide_true, Bool.true_and,
      ite_true, Bool.false_eq_true, ite_false, Option.map_some, Option.map_none, Function.comp_apply]
    all_goals
      rw [hcode]
      rfl
  · simp [*]

end LevelledHE.Lib.SECircuitAlt

end
