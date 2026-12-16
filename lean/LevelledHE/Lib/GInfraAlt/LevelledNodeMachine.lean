module

public import LevelledHE.Lib.GInfraAlt.LevelledLiveMachine
public import LevelledHE.Defs.G.LevelledCircuit
import LevelledHE.Lib.EfficiencyAlt.EvalSchedule
public import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

/-! # Compute the ordered wire copies in the live output cone -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open P2 (BooleanCircuit)

abbrev NodeCoord := ℕ × ℕ
abbrev encNodeCoord : NodeCoord ↪ List Bool := encProd encUnary encUnary

/-- The wire depth table, live gates, and output wire used to continue identity chains. -/
abbrev RawCone := List ℕ × List (ℕ × List ℕ) × List ℕ × ℕ
abbrev encRawCone : RawCone ↪ List Bool :=
  encProd (encList encUnary) (encProd encGateRows (encProd (encList encNat) encNat))

def rawCone (x : RawNandCode) : RawCone :=
  (Circuit.rawDepthTable (σ := nandSignature) x.1 x.2.1, nandGateRows x,
    rawNandLiveWires x, x.2.2.getD 0 0)

theorem rawCone_polyTime : ComputableInPolyTime rawCone encRawNandCode encRawCone := by
  have hx := (id' : ComputableInPolyTime (fun x => x) encRawNandCode encRawNandCode)
  have hd := (Circuit.computableInPolyTime_rawDepthTable (σ := nandSignature) encNandOp).comp
    (hx.fst'.prod hx.snd'.fst')
  exact hd.prod (nandGateRows_polyTime.prod
    (rawNandLiveWires_polyTime.prod (listGetDWithInput hx.snd'.snd' (const 0) 0)))

def rawTopConsumer (cone : RawCone) (w : ℕ) : ℕ :=
  ((cone.2.1.filter fun g => cone.2.2.1.contains g.1 && g.2.contains w).map
    fun g => cone.1.getD g.1 0).foldl max 0

private theorem rawTopConsumer_polyTime :
    ComputableInPolyTime (fun x : RawCone × ℕ => rawTopConsumer x.1 x.2)
      (encProd encRawCone encNat) encUnary := by
  let encX := encProd encRawCone encNat
  let encG := encProd encNat (encList encNat)
  have hc := fst encRawCone encNat
  have hx := fst encX encG
  have hg := snd encX encG
  have hfiltered := filterWithInput (encIn := encX)
    (test := fun x (g : ℕ × List ℕ) => x.1.2.2.1.contains g.1 && g.2.contains x.2)
    hc.snd'.fst' (bool_and' (contains (hc.snd'.snd'.fst'.comp hx) hg.fst')
      (contains hg.snd' hx.snd'))
  have hvals := mapWithInput
    (f := fun (x : RawCone × ℕ) (g : ℕ × List ℕ) => x.1.1.getD g.1 0) hfiltered
    (listGetD_binary (encA := encUnary) 0 (hc.fst'.comp hx) hg.fst')
  exact (unary_foldl_max 0).comp hvals

def rawNodeTest (cone : RawCone) (k w : ℕ) : Bool :=
  let start := cone.1.getD w 0
  cone.2.2.1.contains w &&
    (k == start || (decide (start < k) &&
      (decide (k < rawTopConsumer cone w) || w == cone.2.2.2)))

private theorem rawNodeTest_polyTime :
    ComputableInPolyTime (fun x : RawCone × NodeCoord => rawNodeTest x.1 x.2.1 x.2.2)
      (encProd encRawCone encNodeCoord) encBool := by
  have hc := fst encRawCone encNodeCoord
  have hn := snd encRawCone encNodeCoord
  have hk := hn.fst'
  have hw := unary_to_binary.comp hn.snd'
  have hs := listGetDWithInput hc.fst' hn.snd' 0
  have ht := rawTopConsumer_polyTime.comp (hc.prod hw)
  exact bool_and' (contains hc.snd'.snd'.fst' hw)
    (bool_or' (beq hk hs)
      (bool_and' (unary_lt' hs hk) (bool_or' (unary_lt' hk ht) (beq hw hc.snd'.snd'.snd'))))

def rawLayerNodes (cone : RawCone) (n k : ℕ) : List NodeCoord :=
  ((List.range n).filter (rawNodeTest cone k)).map fun w => (k, w)

private theorem rawLayerNodes_polyTime :
    ComputableInPolyTime (fun x : (RawCone × ℕ) × ℕ => rawLayerNodes x.1.1 x.1.2 x.2)
      (encProd (encProd encRawCone encUnary) encUnary) (encList encNodeCoord) := by
  let encX := encProd (encProd encRawCone encUnary) encUnary
  have hx := fst encX encUnary
  have hw := snd encX encUnary
  have hc := hx.fst'.fst'
  have hk := hx.snd'
  have hfiltered := filterWithInput
    (test := fun (x : (RawCone × ℕ) × ℕ) w => rawNodeTest x.1.1 x.2 w)
    (range.comp (fst (encProd encRawCone encUnary) encUnary).snd')
    (rawNodeTest_polyTime.comp (hc.prod (hk.prod hw)))
  exact mapWithInput (f := fun x w => (x.2, w)) hfiltered (hk.prod hw)

/-- Level-major and wire-minor positions in the live cone. -/
def rawLevelledNodes (L : ℕ) (x : RawNandCode) : List NodeCoord :=
  (List.range (L + 1)).flatMap (rawLayerNodes (rawCone x) (x.1 + x.2.1.length))

theorem rawLevelledNodes_polyTime :
    ComputableInPolyTime (fun x : ℕ × RawNandCode => rawLevelledNodes x.1 x.2)
      (encProd encUnary encRawNandCode) (encList encNodeCoord) := by
  let encX := encProd encUnary encRawNandCode
  have hx := fst encX encUnary
  have hc := hx.snd'
  have hn := unary_add' hc.fst' (length_list' hc.snd'.fst')
  exact flatMapWithInput (range.comp (unary_add' (fst encUnary encRawNandCode) (const 1)))
    (rawLayerNodes_polyTime.comp (((rawCone_polyTime.comp hc).prod hn).prod (snd encX encUnary)))

theorem rawDepthTable_at (C : BooleanCircuit) (w : Wire C.1 C.2.size) :
    (rawCone (C.1, C.2.code)).1.getD w.toNat 0 = layerOf C.2 w := by
  let D : Circuit nandSignature C.1 1 := ⟨C.2.program, fun _ => w⟩
  have h := Circuit.rawDepthCode_code_eq_depth D
  simpa [rawCone, Circuit.rawDepthCode, Circuit.code, D, Circuit.depth, Circuit.outputDepths,
    Fin.foldl_succ, layerOf] using h

private theorem rawTopConsumer_eq (C : BooleanCircuit) (w : Wire C.1 C.2.size) :
    rawTopConsumer (rawCone (C.1, C.2.code)) w.toNat =
      P2.levelledTopConsumer C (P2.levelledLiveWires C) w := by
  let cone := rawCone (C.1, C.2.code)
  have hl : cone.2.2.1 = P2.levelledLiveWires C := rawNandLiveWires_eq C
  have hg := nandGateRows_code C
  let rows (i : Fin C.2.size) := (C.1 + i.val, (C.2.program.lines i).code.2)
  let test (i : Fin C.2.size) := (P2.levelledLiveWires C).contains (rows i).1 &&
    (rows i).2.contains w.toNat
  change (((nandGateRows (C.1, C.2.code)).filter fun g =>
    cone.2.2.1.contains g.1 && g.2.contains w.toNat).map (fun g => cone.1.getD g.1 0)).foldl max 0 = _
  rw [hl, hg]
  change ((((List.finRange C.2.size).map rows).filter fun g =>
    (P2.levelledLiveWires C).contains g.1 && g.2.contains w.toNat).map
      (fun g => cone.1.getD g.1 0)).foldl max 0 = _
  unfold P2.levelledTopConsumer
  generalize List.finRange C.2.size = indices
  suffices h : ∀ start : ℕ, ((((indices).map rows).filter fun g =>
      (P2.levelledLiveWires C).contains g.1 && g.2.contains w.toNat).map
      (fun g => cone.1.getD g.1 0)).foldl max start =
      indices.foldl (fun highest i =>
        if (P2.levelledLiveWires C).contains (C.1 + i.val) &&
            ((C.2.program.lines i).code.2).contains w.toNat then
          max highest (layerOf C.2 (.gate i))
        else highest) start from h 0
  intro start
  induction indices generalizing start with
  | nil => rfl
  | cons i indices ih =>
    have hd : cone.1.getD (rows i).1 0 = layerOf C.2 (.gate i) :=
      rawDepthTable_at C (.gate i)
    cases ht : test i with
    | false =>
      simpa only [List.map_cons, List.filter_cons, List.foldl_cons, show
        ((P2.levelledLiveWires C).contains (C.1 + i.val) &&
          ((C.2.program.lines i).code.2).contains w.toNat) = false from ht,
        show ((P2.levelledLiveWires C).contains (rows i).1 &&
          (rows i).2.contains w.toNat) = false from ht, Bool.false_eq_true, ite_false] using ih start
    | true =>
      simpa only [List.map_cons, List.filter_cons, List.foldl_cons, show
        ((P2.levelledLiveWires C).contains (C.1 + i.val) &&
          ((C.2.program.lines i).code.2).contains w.toNat) = true from ht,
        show ((P2.levelledLiveWires C).contains (rows i).1 &&
          (rows i).2.contains w.toNat) = true from ht, ite_true, hd] using
          ih (max start (layerOf C.2 (.gate i)))

def nodeCoord (C : BooleanCircuit) (node : G.LevelledNode C) : NodeCoord :=
  (node.1, node.2.toNat)

theorem rawLevelledNodes_eq (C : BooleanCircuit) (L : ℕ) :
    rawLevelledNodes L (C.1, C.2.code) = (G.levelledNodes C L).map (nodeCoord C) := by
  let cone := rawCone (C.1, C.2.code)
  let live := P2.levelledLiveWires C
  let test (k : ℕ) (w : Wire C.1 C.2.size) :=
    k == layerOf C.2 w || (decide (layerOf C.2 w < k) &&
      (decide (k < P2.levelledTopConsumer C live w) || w.toNat == (outWire C.2).toNat))
  have htest (k : ℕ) (w : Wire C.1 C.2.size) :
      rawNodeTest cone k w.toNat = (live.contains w.toNat && test k w) := by
    simp only [rawNodeTest, rawDepthTable_at, rawTopConsumer_eq, test, live, cone]
    rw [show (rawCone (C.1, C.2.code)).2.2.1 = P2.levelledLiveWires C from rawNandLiveWires_eq C,
      show (rawCone (C.1, C.2.code)).2.2.2 = (outWire C.2).toNat from rawNandCode_output C]
  have hrow (k : ℕ) (wires : List (Wire C.1 C.2.size)) :
      (((wires.map Wire.toNat).filter (rawNodeTest cone k)).map fun w => (k, w)) =
        ((wires.filterMap (fun w =>
          let kept := match w with
            | .input _ => true
            | .gate _ => live.contains w.toNat
          if kept && test k w then some (k, w) else none)).filter
            (fun node => live.contains node.2.toNat)).map (nodeCoord C) := by
    induction wires with
    | nil => rfl
    | cons w wires ih =>
      simp only [List.map_cons, List.filter_cons, List.filterMap_cons, htest]
      cases w <;> cases hv : live.contains (Wire.toNat (n := C.1) (k := C.2.size) _) <;>
        cases ht : test k _ <;> simp_all [nodeCoord]
  unfold rawLevelledNodes G.levelledNodes P2.levelledNodes
  rw [rawNandCode_size_eq]
  simp only [List.filter_flatMap, List.map_flatMap]
  unfold rawLayerNodes
  rw [← EfficiencyAlt.wireList_map_toNat C.2]
  congr 1
  funext k
  exact hrow k (wireList C.2)

end LevelledHE.Lib.GInfraAlt
end
