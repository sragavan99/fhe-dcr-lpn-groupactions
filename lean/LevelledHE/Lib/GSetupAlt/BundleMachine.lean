module

public import LevelledHE.Lib.GSetupAlt.LaneMachine
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G

theorem laneWidth_unary :
    ComputableInPolyTime (fun b => laneWidth (Grid.mk b)) encUnary encUnary :=
  unary_add' (unary_add' (const 3)
    (unary_mul' id' (Lib.Efficiency.binary_clog_two.comp gridQ_binary)))
    (unary_mul' gridUBits_unary (unary_sum.comp gridPrimes_unary))

private def laneWords (width count : ℕ) (word : List Bool) : List (List Bool) :=
  (List.range count).map fun i => (word.drop (i * width)).take width

private def canonicalLaneWord (p : Grid) (word : List Bool) : Bool :=
  (List.range p.b).all fun i => decide (laneWordWeight p word i < p.Q)

private def rawLevelledDec (p : Grid) (count : ℕ) (secret word : List Bool) : Bool :=
  let lanes := laneWords (laneWidth p) count word
  if secret.length = p.b ∧ word.length = count * laneWidth p ∧
      lanes.all (canonicalLaneWord p) then
    majorityBit (lanes.map (readLaneWord p (natOfBits secret)))
  else false

private theorem mem_laneWords_length {width count : ℕ} {word lane : List Bool}
    (hlen : word.length = count * width) (h : lane ∈ laneWords width count word) :
    lane.length = width := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have hmul := Nat.mul_le_mul_right width (Nat.succ_le_of_lt (List.mem_range.mp hi))
  rw [Nat.succ_mul] at hmul
  simp only [List.length_take, List.length_drop, hlen]
  exact min_eq_left (by omega)

private theorem mapM_option_eq {α β : Type*} (f : α → Option β) (test : α → Bool)
    (value : α → β) (xs : List α)
    (h : ∀ x ∈ xs, f x = if test x then some (value x) else none) :
    xs.mapM f = if xs.all test then some (xs.map value) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, h x (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    cases hx : test x <;> cases hs : xs.all test <;>
      simp [hx, hs, bind, Option.bind]

private theorem decodeBundle_eq (p : Grid) (count : ℕ) (word : List Bool)
    (h : word.length = count * laneWidth p) :
    decodeBundle p count word =
      let lanes := laneWords (laneWidth p) count word
      if lanes.all (canonicalLaneWord p) then
        some (lanes.map fun w => (decodeLaneOfWidth p w).getD (zeroLane p))
      else none := by
  simp only [decodeBundle, decodeBundleWith, h, ite_true]
  conv_lhs =>
    change (List.range count).mapM
      (decodeLane p ∘ fun i => (word.drop (i * laneWidth p)).take (laneWidth p))
    rw [← List.mapM_map]
  change (laneWords (laneWidth p) count word).mapM (decodeLane p) = _
  apply mapM_option_eq
  intro w hw
  have hwidth := mem_laneWords_length h hw
  change (if canonicalLaneWord p w then decodeLaneOfWidth p w else none) = _
  by_cases hcanon : canonicalLaneWord p w = true
  · simp [hcanon, decodeLaneOfWidth, hwidth]
  · simp only [ite_eq_right hcanon]

private theorem rawLevelledDec_eq (p : Grid) (count : ℕ) (secret word : List Bool) :
    rawLevelledDec p count secret word = levelledDec p count secret word := by
  by_cases hsk : secret.length = p.b
  · by_cases hw : word.length = count * laneWidth p
    · simp only [rawLevelledDec, levelledDec, hsk, hw, true_and, ite_true, decodeBundle_eq _ _ _ hw]
      split
      · simp only [readLaneMajority, List.map_map]
        congr 1
        apply List.map_congr_left
        intro w hm
        exact readLaneWord_eq p w (natOfBits secret) (mem_laneWords_length hw hm)
      · rfl
    · simp [rawLevelledDec, levelledDec, hsk, hw, decodeBundle, decodeBundleWith]
  · simp [rawLevelledDec, levelledDec, hsk]

private theorem laneWords_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × List Bool => laneWords x.1 x.2.1 x.2.2)
      (encProd encUnary (encProd encUnary encBits)) (encList encBits) := by
  let input := encProd encUnary (encProd encUnary encBits)
  have ht := snd encUnary (encProd encUnary encBits)
  have hx := fst input encUnary
  have hw := hx.fst'
  have hi := snd input encUnary
  exact mapWithInput (range.comp ht.fst')
    (bitsTakeWithInput (bitsDropWithInput (ht.snd'.comp hx) (unary_mul' hi hw)) hw)

/-- Decryption is polynomial time in the input encoding when grid and lane count are unary. -/
theorem levelledDec_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × List Bool × List Bool =>
      levelledDec ⟨x.1⟩ x.2.1 x.2.2.1 x.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encBits encBits))) encBool := by
  have hb := fst encUnary (encProd encUnary (encProd encBits encBits))
  have ht := snd encUnary (encProd encUnary (encProd encBits encBits))
  have hcount := ht.fst'
  have hsk := ht.snd'.fst'
  have hword := ht.snd'.snd'
  have hw := laneWidth_unary.comp hb
  have hlanes := laneWords_polyTime.comp (hw.prod (hcount.prod hword))
  have hshape := ((length_bits.comp hsk).decide_eq' hb).decide_and
    ((length_bits.comp hword).decide_eq' (unary_mul' hcount hw))
  have hcanon := allWith laneWordCanonical_polyTime hb hlanes
  have hctx := fst (encProd encUnary encNat) encBits
  have hread := readLaneWord_polyTime.comp (hctx.fst'.prod (hctx.snd'.prod
    (snd (encProd encUnary encNat) encBits)))
  have hbits := mapWith hread (hb.prod (Lib.Main.natOfBits_polyTime.comp hsk)) hlanes
  have hvote := unary_lt' ((length_list encBool).comp hbits)
    (unary_mul' (const 2) (countWithInput hbits (const true)))
  refine (ite' (bool_and.comp (hshape.prod hcanon)) hvote (const false)).of_enc_eq fun x =>
    congrArg encBool ?_
  rw [← rawLevelledDec_eq]
  simp only [rawLevelledDec, majorityBit, Function.comp_apply, decide_eq_true_eq,
    Bool.decide_and, Bool.and_eq_true, and_assoc]
  rfl

end LevelledHE.Lib.GSetupAlt
end
