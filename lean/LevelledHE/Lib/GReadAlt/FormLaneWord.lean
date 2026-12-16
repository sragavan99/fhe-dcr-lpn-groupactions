module

public import LevelledHE.Lib.GSetupAlt.BundleMachine
public import LevelledHE.Lib.Efficiency.Enc
import LevelledHE.Lib.GLevelled.WordLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G Lib.GSetupAlt
open Lib.Efficiency (polyTime_writeBits)

private theorem roundDown_polyTime : ComputableInPolyTime roundDown encRat encIntBin := by
  have h := intBin_neg.comp (rat_floor.comp (rat_neg.comp (rat_sub' id' (const (1 / 2)))))
  refine h.of_enc_eq fun x => congrArg encIntBin ?_
  change ⌈x - 1 / 2⌉ = -⌊-(x - 1 / 2)⌋
  rw [Int.floor_neg, neg_neg]

private theorem intToNat_polyTime : ComputableInPolyTime Int.toNat encIntBin encNat := by
  refine (ite' (intBin_lt' id' (const 0)) (const 0) intBin_natAbs).of_enc_eq ?_
  intro z
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    have hn : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    simp only [hn, decide_true, ↓reduceIte, Int.toNat_negSucc]

/-- The classical header fields used in the weights of a newly formed lane. -/
abbrev LaneWeightFields := ℕ × ℕ × ℕ

abbrev encLaneWeightFields : LaneWeightFields ↪ List Bool := encProd encUnary (encProd encNat encNat)

def laneWeightField (f : LaneWeightFields) (i : ℕ) : List Bool :=
  let p := Grid.mk f.1
  let shifted := 2 ^ i * f.2.2 % f.2.1
  let rounded := roundDown ((p.Q : ℚ) * shifted / f.2.1)
  writeBits (Nat.clog 2 p.Q) (rounded.toNat % p.Q)

private theorem laneWeightField_polyTime :
    ComputableInPolyTime (fun x : LaneWeightFields × ℕ => laneWeightField x.1 x.2)
      (encProd encLaneWeightFields encUnary) encBits := by
  let nums := encProd encNat encNat
  have x := fst encLaneWeightFields encUnary
  have hb := (fst encUnary nums).comp x
  have hd := (snd encUnary nums).comp x
  have ho := (fst encNat encNat).comp hd
  have hh := (snd encNat encNat).comp hd
  have hi := snd encLaneWeightFields encUnary
  have hQ := gridQ_binary.comp hb
  have hs := binary_mod' (binary_mul' (binary_two_pow.comp hi) hh) ho
  have hv := rat_div' (rat_mul' (rat_natCast.comp hQ) (rat_natCast.comp hs)) (rat_natCast.comp ho)
  have hr := intToNat_polyTime.comp (roundDown_polyTime.comp hv)
  exact polyTime_writeBits (binary_clog_two.comp hQ) (binary_mod' hr hQ)

def laneWeightWord (f : LaneWeightFields) : List Bool :=
  (List.range f.1).flatMap (laneWeightField f)

theorem laneWeightWord_polyTime : ComputableInPolyTime laneWeightWord encLaneWeightFields encBits :=
  bitsFlatten (mapWith laneWeightField_polyTime id'
    (range.comp (fst encUnary (encProd encNat encNat))))

private theorem ofFn_eq_range_map {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.ofFn fun i : Fin n => f i.val) = (List.range n).map f := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem laneWeightWord_eq (f : LaneWeightFields) :
    laneWeightWord f =
      (List.ofFn fun i => writeBits (Nat.clog 2 (Grid.mk f.1).Q)
        (laneWeights ⟨f.1⟩ f.2.1 f.2.2 i).val).flatten := by
  change (List.range f.1).flatMap (laneWeightField f) =
    (List.ofFn fun i : Fin f.1 => laneWeightField f i.val).flatten
  rw [ofFn_eq_range_map, List.flatMap_def]

/-- Parameters and sampled residues for one prime row of the second grid. -/
abbrev TableWordFields := ℕ × ℕ × ℕ × List ℕ

abbrev encTableWordFields : TableWordFields ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encNat (encList encNat)))

def laneTableField (f : TableWordFields) (row : ℕ) : List Bool :=
  let p := Grid.mk f.1
  let prime := f.2.1
  let n := p.U * f.2.2.1 * row
  let x := n / prime + P2.bitNat (decide (f.2.2.2.getD row 0 < n % prime))
  writeBits p.uBits (x % p.U)

private theorem laneTableField_polyTime :
    ComputableInPolyTime (fun x : TableWordFields × ℕ => laneTableField x.1 x.2)
      (encProd encTableWordFields encUnary) encBits := by
  let tail := encProd encNat (encList encNat)
  let dims := encProd encUnary tail
  have hx := fst encTableWordFields encUnary
  have hb := (fst encUnary dims).comp hx
  have hd := (snd encUnary dims).comp hx
  have hp := unary_to_binary.comp ((fst encUnary tail).comp hd)
  have ht := (snd encUnary tail).comp hd
  have hw := (fst encNat (encList encNat)).comp ht
  have hr := snd encTableWordFields encUnary
  have hU := gridU_binary.comp hb
  have hn := binary_mul' (binary_mul' hU hw) (unary_to_binary.comp hr)
  have hdraw := listGetDWithInput ((snd encNat (encList encNat)).comp ht) hr 0
  have hstep := (of_finite (encIn := encBool) (encOut := encNat) P2.bitNat).comp
    (binary_lt' hdraw (binary_mod' hn hp))
  exact polyTime_writeBits (gridUBits_unary.comp hb)
    (binary_mod' (binary_add' (binary_div' hn hp) hstep) hU)

def laneTableWord (f : TableWordFields) : List Bool :=
  (List.range f.2.1).flatMap (laneTableField f)

private theorem laneTableWord_polyTime : ComputableInPolyTime laneTableWord encTableWordFields encBits := by
  let tail := encProd encNat (encList encNat)
  have hp := (fst encUnary tail).comp (snd encUnary (encProd encUnary tail))
  exact bitsFlatten (mapWith laneTableField_polyTime id' (range.comp hp))

/-- Emit the table fields in the definition's prime and residue order. -/
def laneTablesWord (b : ℕ) (draws : List (List ℕ)) : List Bool :=
  let p := Grid.mk b
  (List.range p.r).flatMap fun k =>
    let prime := p.primes.getD k 0
    let weight := (List.ofFn p.crtWeight).getD k 0
    laneTableWord (b, prime, weight, draws.getD k [])

abbrev encTableDraws := encList (encList encNat)

theorem laneTablesWord_polyTime :
    ComputableInPolyTime (fun x : ℕ × List (List ℕ) => laneTablesWord x.1 x.2)
      (encProd encUnary encTableDraws) encBits := by
  let enc := encProd encUnary encTableDraws
  have ht := fst enc encUnary
  have hb := (fst encUnary encTableDraws).comp ht
  have hrows := (snd encUnary encTableDraws).comp ht
  have hk := snd enc encUnary
  have hp := listGetDWithInput (gridPrimes_unary.comp hb) hk 0
  have hw := listGetDWithInput (gridCRTWeights_binary.comp hb) hk 0
  have hdraws := listGetDWithInput hrows hk []
  exact bitsFlatten (mapWith (laneTableWord_polyTime.comp (hb.prod (hp.prod (hw.prod hdraws))))
    id' (range.comp (gridR_unary.comp (fst encUnary encTableDraws))))

theorem laneTablesWord_eq (p : Grid) (draws : List (List ℕ)) :
    laneTablesWord p.b draws = (List.ofFn fun k : Fin p.r =>
      (List.ofFn fun y : Fin (p.prime k) => writeBits p.uBits
        (laneTableEntry p k y ((draws[k.val]?.getD [])[y.val]?.getD 0)).val).flatten).flatten := by
  cases p with
  | mk b =>
    let p := Grid.mk b
    unfold laneTablesWord
    rw [List.flatMap_def]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi hj
    have hi' : i < p.r := by simpa [p] using hi
    have hprime : p.primes.getD i 0 = p.prime ⟨i, hi'⟩ := by
      rw [List.getD, List.getElem?_eq_getElem (show i < p.primes.length from hi')]
      rfl
    have hw : (List.ofFn p.crtWeight).getD i 0 = p.crtWeight ⟨i, hi'⟩ := by
      rw [List.getD, List.getElem?_ofFn, dite_eq_left hi']
      rfl
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change laneTableWord (b, p.primes.getD i 0, (List.ofFn p.crtWeight).getD i 0, draws.getD i []) = _
    rw [hprime, hw]
    let fields : TableWordFields := (b, p.prime ⟨i, hi'⟩, p.crtWeight ⟨i, hi'⟩, draws.getD i [])
    change (List.range (p.prime ⟨i, hi'⟩)).flatMap (laneTableField fields) =
      (List.ofFn fun y : Fin (p.prime ⟨i, hi'⟩) => laneTableField fields y.val).flatten
    rw [List.flatMap_def, ofFn_eq_range_map]

/-- The raw lane output after successful table draws, including the angle and reported bit. -/
def formedLaneWord (f : LaneWeightFields) (theta : ℕ) (outcome : Bool) (draws : List (List ℕ)) : List Bool :=
  writeBits 2 (theta % 4) ++ [outcome] ++ laneWeightWord f ++ laneTablesWord f.1 draws

abbrev encFormedLaneWordArgs := encProd encLaneWeightFields (encProd encNat (encProd encBool encTableDraws))

theorem formedLaneWord_polyTime : ComputableInPolyTime
    (fun x : LaneWeightFields × ℕ × Bool × List (List ℕ) => formedLaneWord x.1 x.2.1 x.2.2.1 x.2.2.2)
    encFormedLaneWordArgs encBits := by
  let encOutcome := encProd encBool encTableDraws
  let encRest := encProd encNat encOutcome
  have hf := fst encLaneWeightFields encRest
  have hr := snd encLaneWeightFields encRest
  have hb := (fst encUnary (encProd encNat encNat)).comp hf
  have ha := (fst encNat encOutcome).comp hr
  have hs := (snd encNat encOutcome).comp hr
  have hd := (snd encBool encTableDraws).comp hs
  have ho := (of_finite (encIn := encBool) (encOut := encBits) fun b => [b]).comp
    ((fst encBool encTableDraws).comp hs)
  have harg : ComputableInPolyTime (fun x : LaneWeightFields × ℕ × Bool × List (List ℕ) =>
      (x.1.1, x.2.2.2)) encFormedLaneWordArgs (encProd encUnary encTableDraws) := hb.prod hd
  have hc : ComputableInPolyTime (fun x : LaneWeightFields × ℕ × Bool × List (List ℕ) =>
      laneTablesWord x.1.1 x.2.2.2) encFormedLaneWordArgs encBits :=
    by
      have hc := ComputableInPolyTime.comp laneTablesWord_polyTime harg
      exact hc
  have htheta : ComputableInPolyTime
      (fun x : LaneWeightFields × ℕ × Bool × List (List ℕ) => x.2.1 % 4)
      encFormedLaneWordArgs encNat := binary_mod' ha (const 4)
  have ht := polyTime_writeBits (const (encIn := encFormedLaneWordArgs) (encOut := encUnary) 2) htheta
  unfold formedLaneWord
  exact bitsAppend (bitsAppend (bitsAppend ht ho) (laneWeightWord_polyTime.comp hf)) hc

theorem formedLaneWord_eq (p : Grid) (order header : ℕ) (theta : Fin 4) (outcome : Bool)
    (draws : List (List ℕ)) :
    formedLaneWord (p.b, order, header) theta.val outcome draws = (show Lane p from
      { theta, outcome, weights := laneWeights p order header
        tables := fun k y => laneTableEntry p k y ((draws[k.val]?.getD [])[y.val]?.getD 0) }).word := by
  cases p with
  | mk b =>
    rw [formedLaneWord, laneWeightWord_eq, laneTablesWord_eq ⟨b⟩, Nat.mod_eq_of_lt theta.isLt]
    rfl

theorem zeroLaneWord_polyTime :
    ComputableInPolyTime (fun b => (zeroLane ⟨b⟩).word) encUnary encBits :=
  ((bitsReplicate false).comp laneWidth_unary).of_enc_eq fun b =>
    congrArg encBits (Lib.GLevelled.zeroLane_word ⟨b⟩)

end LevelledHE.Lib.GReadAlt

end
