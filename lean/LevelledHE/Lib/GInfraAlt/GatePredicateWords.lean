module

public import LevelledHE.Lib.GInfraAlt.GatePostExpansion
public import LevelledHE.Defs.G.GateInput
public import LevelledHE.Lib.GSetupAlt.BundleMachine
import LevelledHE.Lib.GClosed.LaneCodec
import LevelledHE.Lib.GRead.ExpansionMasks
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! # Reading residue predicates from the framed gate input -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GSetupAlt Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- The weight fields, normalized in the first grid. -/
def rawGateWeights (p : Grid) (word : List Bool) : List ℤ :=
  (List.range p.b).map fun i => ((laneWordWeight p word i % p.Q : ℕ) : ℤ)

private theorem polyTime_rawGateWeights :
    ComputableInPolyTime (fun a : ℕ × List Bool => rawGateWeights ⟨a.1⟩ a.2)
      (encProd encUnary encBits) (encList encIntBin) := by
  let ei := encProd encUnary encBits
  have hhalf := fst ei encUnary
  have hb := hhalf.fst'
  have hi := snd ei encUnary
  have hQ := gridQ_binary.comp hb
  have hw := Lib.Efficiency.binary_clog_two.comp hQ
  have hstart := unary_add' (const 3) (unary_mul' hi hw)
  have hread := Lib.Main.natOfBits_polyTime.comp (bitsTakeWithInput
    (bitsDropWithInput hhalf.snd' hstart) hw)
  exact mapWithInput (range.comp (fst encUnary encBits))
    (intBin_natCast.comp (binary_mod' hread hQ))

/-- The requested bit of each entry in the requested residue table. -/
def rawGateTest (p : Grid) (word : List Bool) (k t : ℕ) : List Bool :=
  let q := p.primes.getD k 0
  let start := 3 + p.b * Nat.clog 2 p.Q + (p.primes.take k).sum * p.uBits
  (List.range q).map fun y =>
    (natOfBits ((word.drop (start + y * p.uBits)).take p.uBits) % p.U).testBit t

private abbrev encRawLaneAt := encProd (encProd encUnary encBits) (encProd encUnary encUnary)

private theorem polyTime_rawGateTest :
    ComputableInPolyTime (fun a : (ℕ × List Bool) × ℕ × ℕ =>
      rawGateTest ⟨a.1.1⟩ a.1.2 a.2.1 a.2.2) encRawLaneAt encBits := by
  let p := encProd encUnary encBits
  let ek := encProd encUnary encUnary
  let e := encRawLaneAt
  have h := fst p ek
  have hk := (snd p ek).fst'
  have hq := listGetDWithInput (gridPrimes_unary.comp h.fst') hk 0
  have harg := fst e encUnary
  have hb := (h.comp harg).fst'
  have hword := (h.comp harg).snd'
  have hk' := hk.comp harg
  have ht := (snd p ek).snd'.comp harg
  have hy := snd e encUnary
  have hQ := gridQ_binary.comp hb
  have hu := gridUBits_unary.comp hb
  have hprefix := unary_sum.comp (listTakeWithInput (gridPrimes_unary.comp hb) hk')
  have hstart := unary_add' (unary_add' (const 3)
    (unary_mul' hb (Lib.Efficiency.binary_clog_two.comp hQ))) (unary_mul' hprefix hu)
  have hentry := Lib.Main.natOfBits_polyTime.comp (bitsTakeWithInput
    (bitsDropWithInput hword (unary_add' hstart (unary_mul' hy hu))) hu)
  have hbit := binary_testBit_binary (binary_mod' hentry (gridU_binary.comp hb))
    (unary_to_binary.comp ht)
  exact mapToBitsWithInput (range.comp hq) hbit

/-- Read a residue predicate from a lane word using the formal prime and bit indices. -/
def rawGatePredicate (p : Grid) (word : List Bool) (k t : ℕ) : RawResiduePredicate :=
  (rawGateWeights p word, rawGateTest p word k t)

private theorem polyTime_rawGatePredicate :
    ComputableInPolyTime (fun a : (ℕ × List Bool) × ℕ × ℕ =>
      rawGatePredicate ⟨a.1.1⟩ a.1.2 a.2.1 a.2.2)
      encRawLaneAt encRawResiduePredicate :=
  (polyTime_rawGateWeights.comp (fst (encProd encUnary encBits) (encProd encUnary encUnary))).prod
    polyTime_rawGateTest

private theorem decodeLaneOfWidth_laneWord {p : Grid} (lane : Lane p) :
    decodeLaneOfWidth p lane.word = some lane := by
  have h := GClosed.decodeLane_word lane
  unfold decodeLane at h
  split at h
  · exact h
  · simp at h

theorem rawGatePredicate_laneWord {p : Grid} (lane : Lane p) (k : Fin p.r) (t : Fin p.uBits) :
    rawGatePredicate p lane.word k.val t.val = residuePredicateWord (lane.predicate k t) := by
  let decoded := (decodeLaneOfWidth p lane.word).getD (zeroLane p)
  have hd : decoded = lane := by simp only [decoded, decodeLaneOfWidth_laneWord, Option.getD_some]
  have hw (i : Fin p.b) : laneWordWeight p lane.word i.val % p.Q = (lane.weights i).val := by
    have h := congrArg (fun a : Lane p => (a.weights i).val) hd
    simpa only [decoded, decodeLaneOfWidth, GLevelled.lane_word_length, ne_self_iff_false, ite_false,
      Option.getD_some] using h
  have ht (y : Fin (p.prime k)) :
      natOfBits ((lane.word.drop (3 + p.b * Nat.clog 2 p.Q +
        (p.primes.take k.val).sum * p.uBits + y.val * p.uBits)).take p.uBits) % p.U =
        (lane.tables k y).val := by
    have h := congrArg (fun a : Lane p => (a.tables k y).val) hd
    simpa only [decoded, decodeLaneOfWidth, GLevelled.lane_word_length, ne_self_iff_false, ite_false,
      Option.getD_some] using h
  simp only [rawGatePredicate, rawGateWeights, rawGateTest, residuePredicateWord, Lane.predicate,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some, Grid.prime]
  congr 1
  · rw [← List.map_coe_finRange_eq_range, List.map_map, List.finRange, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    dsimp only [Function.comp_apply]
    rw [hw]
  · rw [← List.map_coe_finRange_eq_range, List.map_map, List.finRange, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    dsimp only [Function.comp_apply]
    rw [ht i]

/-- Select the `j`th fixed-width lane from its bundle word. -/
def gateBundleLane (p : Grid) (bundle : List Bool) (j : ℕ) : List Bool :=
  (bundle.drop (j * laneWidth p)).take (laneWidth p)

theorem polyTime_gateBundleLane :
    ComputableInPolyTime (fun a : (ℕ × List Bool) × ℕ => gateBundleLane ⟨a.1.1⟩ a.1.2 a.2)
      (encProd (encProd encUnary encBits) encUnary) encBits := by
  have h := fst (encProd encUnary encBits) encUnary
  have hw := laneWidth_unary.comp h.fst'
  exact bitsTakeWithInput (bitsDropWithInput h.snd'
    (unary_mul' (snd (encProd encUnary encBits) encUnary) hw)) hw

theorem gateBundleLane_bundleWord {p : Grid} (lanes : Fin p.c → Lane p) (j : Fin p.c) :
    gateBundleLane p (bundleWord (List.ofFn lanes)) j.val = (lanes j).word := by
  let xs := List.ofFn lanes
  have hj : j.val < xs.length := by simpa only [xs, List.length_ofFn] using j.isLt
  have hl : xs[j.val] = lanes j := List.getElem_ofFn _
  have hs : xs = xs.take j.val ++ lanes j :: xs.drop (j.val + 1) := by
    rw [← hl, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hlen : (bundleWord (xs.take j.val)).length = j.val * laneWidth p := by
    rw [GLevelled.bundleWord_length, List.length_take, min_eq_left hj.le]
  unfold gateBundleLane
  change ((bundleWord xs).drop (j.val * laneWidth p)).take (laneWidth p) = _
  conv_lhs => rw [hs]
  simp only [bundleWord, List.flatMap_append, List.flatMap_cons]
  rw [List.drop_left' (show ((xs.take j.val).flatMap Lane.word).length = _ from hlen),
    List.take_left' (GLevelled.lane_word_length (lanes j))]

/-- Predicates tagged by their formal variable index. -/
abbrev IndexedPredicates := List (ℕ × RawResiduePredicate)

abbrev encIndexedPredicates := encList (encProd encNat encRawResiduePredicate)

/-- List the indexed predicates of one lane. -/
def rawLanePredicates (p : Grid) (word : List Bool) (lane : ℕ) : IndexedPredicates :=
  (List.range p.r).flatMap fun k =>
    (List.range p.uBits).map fun t =>
      ((lane * p.r + k) * p.uBits + t, rawGatePredicate p word k t)

private theorem polyTime_rawLanePredicates :
    ComputableInPolyTime (fun a : (ℕ × List Bool) × ℕ =>
      rawLanePredicates ⟨a.1.1⟩ a.1.2 a.2)
      (encProd (encProd encUnary encBits) encUnary) encIndexedPredicates := by
  let e := encProd (encProd encUnary encBits) encUnary
  let f := encProd e encUnary
  have houter := fst (encProd encUnary encBits) encUnary
  have hk := snd e encUnary
  have hstep := fst f encUnary
  have ha := (fst e encUnary).comp hstep
  have hbw := (fst (encProd encUnary encBits) encUnary).comp ha
  have hl := (snd (encProd encUnary encBits) encUnary).comp ha
  have hb := hbw.fst'
  have ht := snd f encUnary
  have hp := (snd e encUnary).comp hstep
  have hr := gridR_unary.comp hb
  have hu := gridUBits_unary.comp hb
  have hindex := unary_to_binary.comp (unary_add'
    (unary_mul' (unary_add' (unary_mul' hl hr) hp) hu) ht)
  have hpred := polyTime_rawGatePredicate.comp (hbw.prod (hp.prod ht))
  have hitem : ComputableInPolyTime (fun a : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ =>
      ((a.1.1.2 * (Grid.mk a.1.1.1.1).r + a.1.2) * (Grid.mk a.1.1.1.1).uBits + a.2,
        rawGatePredicate ⟨a.1.1.1.1⟩ a.1.1.1.2 a.1.2 a.2))
      (encProd f encUnary) (encProd encNat encRawResiduePredicate) :=
    (hindex.prod hpred).of_enc_eq fun _ => rfl
  have hrows := mapWithInput
    (f := fun a t => ((a.1.2 * (Grid.mk a.1.1.1).r + a.2) * (Grid.mk a.1.1.1).uBits + t,
      rawGatePredicate ⟨a.1.1.1⟩ a.1.1.2 a.2 t))
    (range.comp (gridUBits_unary.comp (houter.comp (fst e encUnary)).fst')) hitem
  exact flatMapWithInput (f := fun a k => (List.range (Grid.mk a.1.1).uBits).map fun t =>
    ((a.2 * (Grid.mk a.1.1).r + k) * (Grid.mk a.1.1).uBits + t, rawGatePredicate ⟨a.1.1⟩ a.1.2 k t))
    (range.comp (gridR_unary.comp houter.fst')) hrows

/-- List all predicates of an operand bundle, tagging them with its side index. -/
def rawBundlePredicates (p : Grid) (word : List Bool) (side : Bool) : IndexedPredicates :=
  (List.range p.c).flatMap fun j =>
    rawLanePredicates p (gateBundleLane p word j) (P2.bitNat side * p.c + j)

private theorem polyTime_rawBundlePredicates :
    ComputableInPolyTime (fun a : (ℕ × List Bool) × Bool =>
      rawBundlePredicates ⟨a.1.1⟩ a.1.2 a.2)
      (encProd (encProd encUnary encBits) encBool) encIndexedPredicates := by
  let e := encProd (encProd encUnary encBits) encBool
  have ha := fst e encUnary
  have hi := snd e encUnary
  have hb := (fst (encProd encUnary encBits) encBool).comp ha
  have hs := (snd (encProd encUnary encBits) encBool).comp ha
  have hword := polyTime_gateBundleLane.comp (hb.prod hi)
  have hindex := unary_add' (hs.ite' (const 201) (const 0)) hi
  have hstep : ComputableInPolyTime (fun a : ((ℕ × List Bool) × Bool) × ℕ =>
      rawLanePredicates ⟨a.1.1.1⟩ (gateBundleLane ⟨a.1.1.1⟩ a.1.1.2 a.2)
        (P2.bitNat a.1.2 * 201 + a.2)) (encProd e encUnary) encIndexedPredicates :=
    (polyTime_rawLanePredicates.comp ((hb.fst'.prod hword).prod hindex)).of_enc_eq
      (fun ⟨⟨⟨b, word⟩, side⟩, j⟩ => by cases side <;> simp [P2.bitNat, Function.comp_apply])
  exact (flatMapWithInput (range.comp (const 201)) hstep).of_enc_eq fun _ => rfl

/-- The predicate bank for both operand bundles in formal variable order. -/
def rawGatePredicates (p : Grid) (left right : List Bool) : IndexedPredicates :=
  rawBundlePredicates p left false ++ rawBundlePredicates p right true

theorem polyTime_rawGatePredicates :
    ComputableInPolyTime (fun a : ℕ × List Bool × List Bool => rawGatePredicates ⟨a.1⟩ a.2.1 a.2.2)
      (encProd encUnary (encProd encBits encBits)) encIndexedPredicates := by
  have hl := fst encUnary (encProd encBits encBits)
  have hr := snd encUnary (encProd encBits encBits)
  have h := listAppend' (polyTime_rawBundlePredicates.comp ((hl.prod hr.fst').prod (const false)))
    (polyTime_rawBundlePredicates.comp ((hl.prod hr.snd').prod (const true)))
  exact h.of_enc_eq fun _ => rfl

private theorem rawBundlePredicates_eq (p : Grid) (lanes : Fin p.c → Lane p) (side : Bool) :
    rawBundlePredicates p (bundleWord (List.ofFn lanes)) side =
      (List.finRange p.c).flatMap fun j =>
        (List.finRange p.r).flatMap fun k =>
          (List.finRange p.uBits).map fun t =>
            (GateVariable.index (p := p) ((side, j), k, t), residuePredicateWord ((lanes j).predicate k t)) := by
  simp only [rawBundlePredicates]
  rw [← List.map_coe_finRange_eq_range (n := p.c), List.flatMap_map]
  congr 1
  funext j
  simp only [gateBundleLane_bundleWord, rawLanePredicates]
  rw [← List.map_coe_finRange_eq_range (n := p.r), List.flatMap_map]
  congr 1
  funext k
  rw [← List.map_coe_finRange_eq_range (n := p.uBits), List.map_map]
  congr 1
  funext t
  simp only [Function.comp_apply, rawGatePredicate_laneWord, GateVariable.index]

theorem rawGatePredicates_eq (p : Grid) (left right : Fin p.c → Lane p) :
    rawGatePredicates p (bundleWord (List.ofFn left)) (bundleWord (List.ofFn right)) =
      (gateVariables p).map fun v => (v.index, residuePredicateWord (variablePredicate p left right v)) := by
  simp only [rawGatePredicates, rawBundlePredicates_eq, gateVariables, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append, List.map_flatMap, List.map_map,
    Function.comp_def, variablePredicate, gateLaneAt, Bool.false_eq_true, ite_false, ite_true]

/-- Replace every mask by its list of predicates in increasing formal variable order. -/
def gateTermsFromMasks (bank : IndexedPredicates) (masks : List ℕ) :
    List (List RawResiduePredicate) :=
  masks.map fun mask => (bank.filter (fun a => mask.testBit a.1)).map Prod.snd

theorem polyTime_gateTermsFromMasks :
    ComputableInPolyTime (fun x : IndexedPredicates × List ℕ => gateTermsFromMasks x.1 x.2)
      (encProd encIndexedPredicates (encList encNat)) (encList (encList encRawResiduePredicate)) := by
  let e := encProd encIndexedPredicates encNat
  let pair := encProd encNat encRawResiduePredicate
  have htest := binary_testBit_binary ((fst e pair).snd') ((snd e pair).fst')
  have hfiltered := filterWithInput (test := fun x y => x.2.testBit y.1)
    (fst encIndexedPredicates encNat) htest
  have hterm := (ComputableInPolyTime.map (snd encNat encRawResiduePredicate)).comp hfiltered
  exact mapWith hterm (fst encIndexedPredicates (encList encNat))
    (snd encIndexedPredicates (encList encNat))

/-- The masks of the formal expansion recover its lifted predicate lists exactly. -/
theorem gateTermsFromMasks_eq (p : Grid) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) :
    gateTermsFromMasks
      (rawGatePredicates p (bundleWord (List.ofFn left)) (bundleWord (List.ofFn right)))
      ((gateExpansion p F left right).map gateMonomialMask) =
    (gateExpansion p F left right).map (monomialPredicateWords p left right) := by
  rw [gateTermsFromMasks, rawGatePredicates_eq, GRead.gateExpansion_masks]
  simp only [gateExpansion, List.map_filterMap]
  generalize List.range (2 ^ p.W) = indices
  induction indices with
  | nil => rfl
  | cons mask indices ih =>
    simp only [List.filter_cons, List.filterMap_cons]
    by_cases hb : (binaryMobius p.W
        (fun m => gateFormalRead F left right (fun v => m.testBit v.index)))[mask]?.getD false = true
    · simp only [hb, ite_true, List.map_cons, Option.map_some, List.filter_map, List.map_map,
        Function.comp_def, monomialPredicateWords] at ih ⊢
      rw [ih]
    · simp only [hb]
      exact ih

end LevelledHE.Lib.GInfraAlt
end
