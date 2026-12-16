module

public import LevelledHE.Defs.G.ClosedEval
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range

@[expose] public section

namespace LevelledHE.Lib.GCycleAlt

open G Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- The two initial point words and the dictionary pairs, in key order. -/
abbrev ClosedEvalWords := P2.PointPair (List Bool) × List (P2.PointPair (List Bool))

abbrev encPointWords := encProd encBits encBits

abbrev encClosedEvalWords := encProd encPointWords (encList encPointWords)

abbrev ClosedEvalFieldsInput := ℕ × ℕ × List Bool

abbrev encClosedEvalFieldsInput := encProd encUnary (encProd encUnary encBits)

/-- Read a fixed-width point word at the given offset. -/
def closedEvalWordAt (width start : ℕ) (word : List Bool) : List Bool :=
  (List.range width).map fun i => word[start + i]?.getD false

/-- Read two consecutive point words at the given offset. -/
def closedEvalPairAt (width start : ℕ) (word : List Bool) : P2.PointPair (List Bool) :=
  (closedEvalWordAt width start word, closedEvalWordAt width (start + width) word)

private theorem readWord_polyTime {α : Type} {enc : α ↪ List Bool}
    {width start : α → ℕ} {word : α → List Bool}
    (hw : ComputableInPolyTime width enc encUnary)
    (hs : ComputableInPolyTime start enc encUnary)
    (hb : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun x => closedEvalWordAt (width x) (start x) (word x)) enc encBits := by
  have hx := fst enc encUnary
  have hi := snd enc encUnary
  have hbit := (bitsGetD false).comp ((hb.comp hx).prod (unary_add' (hs.comp hx) hi))
  have hbit' : ComputableInPolyTime
      (fun x : α × ℕ => (word x.1)[start x.1 + x.2]?.getD false)
      (encProd enc encUnary) encBool := by
    simpa only [Function.comp_def, List.getD_eq_getElem?_getD] using hbit
  exact (bits_encList_polyTime encBool).2.comp
    (mapWithInput (f := fun x i => (word x)[start x + i]?.getD false) (range.comp hw) hbit')

theorem closedEvalPairAt_polyTime {α : Type} {enc : α ↪ List Bool}
    {width start : α → ℕ} {word : α → List Bool}
    (hw : ComputableInPolyTime width enc encUnary)
    (hs : ComputableInPolyTime start enc encUnary)
    (hb : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun x => closedEvalPairAt (width x) (start x) (word x)) enc encPointWords :=
  (readWord_polyTime hw hs hb).prod (readWord_polyTime hw (unary_add' hs hw) hb)

/-- Decode the fields without requiring a point to lie in the canonical encoding image. -/
def decodeClosedEvalWords (x : ClosedEvalFieldsInput) : Option ClosedEvalWords :=
  let (count, width, word) := x
  if word.length = 2 * width + count * (2 * width) then
    some (closedEvalPairAt width 0 word,
      (List.range count).map fun j => closedEvalPairAt width (j * (2 * width)) (word.drop (2 * width)))
  else none

/-- The width-only field decoder is polynomial in the unary dimensions and raw word. -/
theorem decodeClosedEvalWords_polyTime :
    ComputableInPolyTime decodeClosedEvalWords encClosedEvalFieldsInput (encOption encClosedEvalWords) := by
  let enc := encClosedEvalFieldsInput
  have hc := fst encUnary (encProd encUnary encBits)
  have hw := (snd encUnary (encProd encUnary encBits)).fst'
  have hb := (snd encUnary (encProd encUnary encBits)).snd'
  have h2 := unary_mul' (const 2) hw
  have hcheck := (length_bits.comp hb).decide_eq' (unary_add' h2 (unary_mul' hc h2))
  have hpoints := closedEvalPairAt_polyTime hw (const 0) hb
  have hx := fst enc encUnary
  have hj := snd enc encUnary
  have hpairs := mapWithInput
    (f := fun (x : ClosedEvalFieldsInput) j =>
      closedEvalPairAt x.2.1 (j * (2 * x.2.1)) (x.2.2.drop (2 * x.2.1)))
    (range.comp hc) (closedEvalPairAt_polyTime (hw.comp hx) (unary_mul' hj (h2.comp hx))
      ((bitsDropWithInput hb h2).comp hx))
  have hsome := (optionSome encClosedEvalWords).comp (hpoints.prod hpairs)
  exact (ite' hcheck hsome (const none)).of_enc_eq fun x => by
    simp only [decodeClosedEvalWords, Function.comp_apply, decide_eq_true_eq]

/-- Write the two raw point registers as separate words. -/
def pointWords {width : ℕ} (pair : P2.RawPointPair width) : P2.PointPair (List Bool) :=
  (List.ofFn pair.1, List.ofFn pair.2)

/-- Erase the dependent point and dictionary dimensions in dictionary order. -/
def closedEvalKeyWords {count width : ℕ} (key : ClosedEvalKey count width) : ClosedEvalWords :=
  (pointWords key.points, (List.finRange count).map fun j => pointWords (key.pairs j))

private theorem readWord_eq (width start : ℕ) (word : List Bool) :
    closedEvalWordAt width start word = List.ofFn (fun i : Fin width => word[start + i.val]?.getD false) := by
  rw [closedEvalWordAt, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  rfl

private theorem readPair_at_start (width : ℕ) (word : List Bool) :
    closedEvalPairAt width 0 word =
      (List.ofFn (fun i : Fin width => (word.take (2 * width))[i.val]?.getD false),
        List.ofFn (fun i : Fin width => (word.take (2 * width))[width + i.val]?.getD false)) := by
  unfold closedEvalPairAt
  rw [readWord_eq, readWord_eq]
  simp only [Nat.zero_add]
  congr 1
  · congr 1
    funext i
    rw [List.getElem?_take_of_lt (by have := i.isLt; omega)]
  · congr 1
    funext i
    rw [List.getElem?_take_of_lt (by have := i.isLt; omega)]

/-- The machine parser accepts and rejects exactly the same raw words as the evaluator. -/
theorem decodeClosedEvalWords_agrees (count width : ℕ) (word : List Bool) :
    decodeClosedEvalWords (count, width, word) =
      (decodeClosedEvalFields count width word).map closedEvalKeyWords := by
  unfold decodeClosedEvalWords decodeClosedEvalFields P2.decodePointPair
  dsimp only
  by_cases hshort : 2 * width ≤ word.length
  · rw [List.length_take, Nat.min_eq_left hshort, ite_eq_left rfl]
    by_cases hlen : word.length = 2 * width + count * (2 * width)
    · have htail : (word.drop (2 * width)).length = count * (2 * width) := by
        rw [List.length_drop]
        omega
      simp only [hlen, ite_true, Bind.bind, Option.bind, htail, Option.map_some, closedEvalKeyWords, pointWords]
      rw [readPair_at_start, ← List.map_coe_finRange_eq_range, List.map_map]
      congr 2
      apply congrArg (fun f : Fin count → P2.PointPair (List Bool) => (List.finRange count).map f)
      funext j
      simp only [Function.comp_apply, closedEvalPairAt, readWord_eq]
    · have htail : (word.drop (2 * width)).length ≠ count * (2 * width) := by
        rw [List.length_drop]
        omega
      simp only [hlen, ite_false, Bind.bind, Option.bind, htail, Option.map_none]
  · have hfirst : (word.take (2 * width)).length ≠ 2 * width := by
      rw [List.length_take, Nat.min_eq_right (by omega)]
      omega
    have hlen : word.length ≠ 2 * width + count * (2 * width) := by omega
    simp only [hlen, hfirst, ite_false, Bind.bind, Option.bind, Option.map_none]

end LevelledHE.Lib.GCycleAlt

end
