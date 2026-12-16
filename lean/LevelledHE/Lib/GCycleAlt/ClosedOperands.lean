module

public import LevelledHE.Lib.GCycleAlt.ClosedEvalFields
public import LevelledHE.Lib.GSetupAlt.BundleMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

@[expose] public section

namespace LevelledHE.Lib.GCycleAlt

open G Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- A fresh operand carries its two point words. An evaluated operand carries its
width-checked bundle payload. -/
abbrev ClosedOperandCode := P2.PointPair (List Bool) ⊕ List Bool

abbrev encClosedOperandCode := encSum encPointWords encBits

abbrev ClosedOperandInput := ℕ × ℕ × P2.PointPair (List Bool) × List Bool

abbrev encClosedOperandInput :=
  encProd encUnary (encProd encUnary (encProd encPointWords encBits))

/-- Normalize one operand using the fresh pair from the key as the fallback. -/
def closedOperandCode (x : ClosedOperandInput) : ClosedOperandCode :=
  let (width, bundleBits, fallback, word) := x
  let payload := word.drop 1
  if word[0]?.getD false then
    if payload.length = bundleBits then .inr payload else .inl fallback
  else if word.length = 1 + 2 * width then .inl (closedEvalPairAt width 0 payload)
  else .inl fallback

theorem closedOperandCode_polyTime :
    ComputableInPolyTime closedOperandCode encClosedOperandInput encClosedOperandCode := by
  have hi := id' (encIn := encClosedOperandInput)
  have hw := hi.fst'
  have hb := hi.snd'.fst'
  have hf := hi.snd'.snd'.fst'
  have hword := hi.snd'.snd'.snd'
  have hp := bitsDropWithInput hword (const 1)
  have htag := (bitsGetD false).comp (hword.prod (const 0))
  have hpair := closedEvalPairAt_polyTime hw (const 0) hp
  have heval := (length_bits.comp hp).decide_eq' hb
  have hfresh := (length_bits.comp hword).decide_eq' (unary_add' (const 1) (unary_mul' (const 2) hw))
  have hinl := sumInl encPointWords encBits
  have hinr := sumInr encPointWords encBits
  have hbad := hinl.comp hf
  have he := ite' heval (hinr.comp hp) hbad
  have hr := ite' hfresh (hinl.comp hpair) hbad
  exact (ite' htag he hr).of_enc_eq fun x => by
    simp only [closedOperandCode, Function.comp_def, decide_eq_true_eq, List.getD_eq_getElem?_getD]

private theorem bundleOfWidth_some (p : Grid) (n : ℕ) (word : List Bool)
    (h : word.length = n * laneWidth p) :
    (decodeBundleOfWidth p n word).isSome = true := by
  rw [decodeBundleOfWidth, decodeBundleWith, ite_eq_left h]
  let parse : ℕ → Option (Lane p) := fun i =>
    decodeLaneOfWidth p ((word.drop (i * laneWidth p)).take (laneWidth p))
  have hparse (i : ℕ) (hi : i < n) : (parse i).isSome = true := by
    have hbound := Nat.mul_le_mul_right (laneWidth p) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul, ← h] at hbound
    have hslice : ((word.drop (i * laneWidth p)).take (laneWidth p)).length = laneWidth p := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    simp only [parse, decodeLaneOfWidth, hslice, ne_eq, not_true_eq_false, ite_false, Option.isSome_some]
  change ((List.range n).mapM parse).isSome = true
  have hall (l : List ℕ) (hl : ∀ i ∈ l, (parse i).isSome = true) :
      (l.mapM parse).isSome = true := by
    induction l with
    | nil => rfl
    | cons i is ih =>
      have hi := hl i (List.mem_cons_self ..)
      have hs := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      cases hfirst : parse i <;> simp [hfirst] at hi
      cases hrest : List.mapM parse is <;> simp [hrest] at hs
      simp [List.mapM_cons, hfirst, hrest]
  exact hall _ (fun i hi => hparse i (List.mem_range.mp hi))

private theorem pointWords_decode {width : ℕ} {word : List Bool} {pair : P2.RawPointPair width}
    (h : P2.decodePointPair width word = some pair) :
    pointWords pair = closedEvalPairAt width 0 word := by
  unfold P2.decodePointPair at h
  split at h
  · rw [← Option.some.inj h]
    simp only [pointWords, closedEvalPairAt, closedEvalWordAt, Nat.zero_add,
      ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
    rfl
  · simp at h

/-- The descriptor retains fresh point registers or the exact evaluated payload. -/
theorem closedOperandCode_agrees (p : Params) {count width : ℕ} (key : ClosedEvalKey count width)
    (word : List Bool) :
    closedOperandCode (width, p.nu * laneWidth p.grid, pointWords key.points, word) =
      match closedEvalInput p key word with
      | .fresh pair => .inl (pointWords pair)
      | .evaluated _ => .inr (word.drop 1) := by
  cases word with
  | nil =>
    have hn : 0 ≠ 1 + 2 * width := by omega
    simp [closedOperandCode, closedEvalInput, decodeClosedCiphertext, hn]
  | cons tag payload =>
    cases tag
    · by_cases h : payload.length = 2 * width
      · have hi : P2.decodePointPair width payload = some
            (fun i : Fin width => payload[i.val]?.getD false, fun i : Fin width => payload[width + i.val]?.getD false) :=
          ite_eq_left h
        have hp : payload.length + 1 = 1 + 2 * width := by omega
        simpa [closedOperandCode, closedEvalInput, decodeClosedCiphertext, hi, hp] using
          congrArg (Sum.inl (β := List Bool)) (pointWords_decode hi).symm
      · have hn : P2.decodePointPair width payload = none := ite_eq_right h
        have hp : payload.length + 1 ≠ 1 + 2 * width := by omega
        simp [closedOperandCode, closedEvalInput, decodeClosedCiphertext, hn, hp]
    · by_cases h : payload.length = p.nu * laneWidth p.grid
      · have hs := bundleOfWidth_some p.grid p.nu payload h
        cases he : decodeBundleOfWidth p.grid p.nu payload with
        | none => simp [he] at hs
        | some lanes => simp [closedOperandCode, closedEvalInput, decodeClosedCiphertext, h, he]
      · simp [closedOperandCode, closedEvalInput, decodeClosedCiphertext, h,
          decodeBundleOfWidth, decodeBundleWith]

end LevelledHE.Lib.GCycleAlt

end
