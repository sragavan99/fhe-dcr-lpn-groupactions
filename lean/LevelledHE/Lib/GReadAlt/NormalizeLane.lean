module

public import LevelledHE.Lib.GReadAlt.FormLaneWord
import LevelledHE.Lib.GSetupAlt.LaneMachine
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G P2 Lib.GSetupAlt
open Lib.Efficiency (polyTime_writeBits)

set_option maxHeartbeats 1000000

private abbrev encLaneNormalArgs := encProd encUnary encBits

private def normalizedWeight (x : ℕ × List Bool) (i : ℕ) : List Bool :=
  let p := Grid.mk x.1
  writeBits (Nat.clog 2 p.Q) (laneWordWeight p x.2 i % p.Q)

private theorem normalizedWeight_polyTime :
    ComputableInPolyTime (fun z : (ℕ × List Bool) × ℕ => normalizedWeight z.1 z.2)
      (encProd encLaneNormalArgs encUnary) encBits := by
  have hx := fst encLaneNormalArgs encUnary
  have hi := snd encLaneNormalArgs encUnary
  have hQ := gridQ_binary.comp hx.fst'
  have hw := Lib.Efficiency.binary_clog_two.comp hQ
  have hbits := bitsTakeWithInput (bitsDropWithInput hx.snd' (unary_add' (const 3) (unary_mul' hi hw))) hw
  exact polyTime_writeBits hw (binary_mod' (Lib.Main.natOfBits_polyTime.comp hbits) hQ)

private def normalizedWeights (x : ℕ × List Bool) : List Bool :=
  ((List.range x.1).map (normalizedWeight x)).flatten

private theorem normalizedWeights_polyTime :
    ComputableInPolyTime normalizedWeights encLaneNormalArgs encBits :=
  bitsFlatten (mapWith normalizedWeight_polyTime id' (range.comp (fst encUnary encBits)))

private def normalizedEntry (x : ℕ × List Bool) (start row : ℕ) : List Bool :=
  let p := Grid.mk x.1
  let value := natOfBits ((x.2.drop (start + row * p.uBits)).take p.uBits)
  writeBits p.uBits (value % p.U)

private abbrev EntryFields := (ℕ × List Bool) × ℕ × ℕ
private abbrev encEntryFields := encProd encLaneNormalArgs (encProd encUnary encUnary)

private theorem normalizedEntry_polyTime : ComputableInPolyTime
    (fun x : EntryFields => normalizedEntry x.1 x.2.1 x.2.2) encEntryFields encBits := by
  have hx := fst encLaneNormalArgs (encProd encUnary encUnary)
  have ht := snd encLaneNormalArgs (encProd encUnary encUnary)
  have hu := gridUBits_unary.comp hx.fst'
  have hU := gridU_binary.comp hx.fst'
  have hstart := unary_add' ht.fst' (unary_mul' ht.snd' hu)
  have hword := bitsTakeWithInput (bitsDropWithInput hx.snd' hstart) hu
  exact polyTime_writeBits hu (binary_mod' (Lib.Main.natOfBits_polyTime.comp hword) hU)

private def normalizedTable (x : ℕ × List Bool) (k : ℕ) : List Bool :=
  let p := Grid.mk x.1
  let start := 3 + p.b * Nat.clog 2 p.Q + (p.primes.take k).sum * p.uBits
  ((List.range (p.primes.getD k 0)).map (normalizedEntry x start)).flatten

private theorem normalizedTable_polyTime :
    ComputableInPolyTime (fun z : (ℕ × List Bool) × ℕ => normalizedTable z.1 z.2)
      (encProd encLaneNormalArgs encUnary) encBits := by
  let ei := encProd encLaneNormalArgs encUnary
  have hx := fst encLaneNormalArgs encUnary
  have hk := snd encLaneNormalArgs encUnary
  have hb := hx.fst'
  have hp := gridPrimes_unary.comp hb
  have hq := listGetDWithInput hp hk 0
  have hw := Lib.Efficiency.binary_clog_two.comp (gridQ_binary.comp hb)
  have hs := unary_sum.comp (listTakeWithInput hp hk)
  have hu := gridUBits_unary.comp hb
  have hstart := unary_add' (unary_add' (const 3) (unary_mul' hb hw)) (unary_mul' hs hu)
  have hz := fst ei encUnary
  have hrow := snd ei encUnary
  have hstep := normalizedEntry_polyTime.comp ((hx.comp hz).prod ((hstart.comp hz).prod hrow))
  exact bitsFlatten (mapWith hstep id' (range.comp hq))

private def normalizedTables (x : ℕ × List Bool) : List Bool :=
  ((List.range (Grid.mk x.1).r).map (normalizedTable x)).flatten

private theorem normalizedTables_polyTime :
    ComputableInPolyTime normalizedTables encLaneNormalArgs encBits :=
  bitsFlatten (mapWith normalizedTable_polyTime id' (range.comp (gridR_unary.comp (fst encUnary encBits))))

private def normalizeExactLane (x : ℕ × List Bool) : List Bool :=
  writeBits 2 (natOfBits (x.2.take 2) % 4) ++ [x.2[2]?.getD false] ++
    normalizedWeights x ++ normalizedTables x

private theorem normalizeExactLane_polyTime :
    ComputableInPolyTime normalizeExactLane encLaneNormalArgs encBits := by
  have hw := snd encUnary encBits
  have htheta := binary_mod' (Lib.Main.natOfBits_polyTime.comp (bitsTakeWithInput hw (const 2))) (const 4)
  have htheta := polyTime_writeBits (const 2) htheta
  have hbit := bitsGetDWithInput hw (const 2) false
  have hout := (of_finite (encIn := encBool) (encOut := encBits) fun b => [b]).comp hbit
  exact bitsAppend (bitsAppend (bitsAppend htheta hout) normalizedWeights_polyTime) normalizedTables_polyTime

/-- Normalize a width-valid compact lane to its canonical word. An invalid width decodes
to the same zero lane used by the evaluator. -/
@[no_expose] def normalizedLaneWord (b : ℕ) (word : List Bool) : List Bool :=
  if word.length = laneWidth ⟨b⟩ then normalizeExactLane (b, word) else (zeroLane ⟨b⟩).word

theorem normalizedLaneWord_polyTime : ComputableInPolyTime
    (fun x : ℕ × List Bool => normalizedLaneWord x.1 x.2) (encProd encUnary encBits) encBits := by
  have hw := length_bits.comp (snd encUnary encBits)
  have hb := fst encUnary encBits
  have ht := beq hw (laneWidth_unary.comp hb)
  have h := ite' ht normalizeExactLane_polyTime (zeroLaneWord_polyTime.comp hb)
  exact h.of_enc_eq fun x => by simp only [Function.comp_apply, beq_iff_eq, normalizedLaneWord]

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem normalizedLaneWord_eq (p : Grid) (word : List Bool) :
    normalizedLaneWord p.b word = ((decodeLaneOfWidth p word).getD (zeroLane p)).word := by
  cases p with
  | mk b =>
    let p := Grid.mk b
    change normalizedLaneWord b word = ((decodeLaneOfWidth p word).getD (zeroLane p)).word
    by_cases h : word.length = laneWidth (Grid.mk b)
    · have h' : ¬word.length ≠ laneWidth p := fun hne => hne h
      rw [normalizedLaneWord, ite_eq_left h, decodeLaneOfWidth, ite_eq_right h']
      simp only [Option.getD_some, G.Lane.word, normalizeExactLane]
      congr 1
      · rw [normalizedWeights, map_range_eq_ofFn]
        rfl
      · unfold normalizedTables
        rw [map_range_eq_ofFn]
        congr 1
        apply List.ofFn_inj.mpr
        funext k
        have hq : p.primes.getD k.val 0 = p.prime k := List.getD_eq_getElem _ _ k.isLt
        change normalizedTable (b, word) k.val = _
        unfold normalizedTable
        change ((List.range (p.primes.getD k.val 0)).map _).flatten = _
        rw [hq, map_range_eq_ofFn]
        rfl
    · have h' : word.length ≠ laneWidth p := h
      rw [normalizedLaneWord, ite_eq_right h, decodeLaneOfWidth, ite_eq_left h']
      rfl

end LevelledHE.Lib.GReadAlt

end
