module

public import LevelledHE.Defs.G.LevelledEval
public import LevelledHE.Lib.GSetupAlt.GridMachine
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G

def chosenWeight (p : Grid) (actor : ℕ) (word : List Bool) (i : ℕ) : ℕ :=
  (laneWordWeight p word i % p.Q) * P2.bitNat (actor.testBit i)

def wordForm (p : Grid) (actor : ℕ) (word : List Bool) : ℕ :=
  ((List.range p.b).map (chosenWeight p actor word)).sum

def tableWordValue (p : Grid) (form : ℕ) (word : List Bool) (k : ℕ) : ℕ :=
  let q := p.primes.getD k 0
  let y := if q = 0 then 0 else form % q
  let start := 3 + p.b * Nat.clog 2 p.Q + (p.primes.take k).sum * p.uBits
  natOfBits ((word.drop (start + y * p.uBits)).take p.uBits) % p.U

def wordTableSum (p : Grid) (form : ℕ) (word : List Bool) : ℕ :=
  ((List.range p.r).map (tableWordValue p form word)).sum

/-- Read a raw lane using integer fields, without constructing dependent tables. -/
def readLaneWord (p : Grid) (actor : ℕ) (word : List Bool) : Bool :=
  let theta := natOfBits (word.take 2) % 4
  let offset := (5 - theta) * p.U / 4
  let total := offset + wordTableSum p (wordForm p actor word) word
  word.getD 2 false ^^ decide (p.U ≤ 2 * (total % p.U))

private theorem natOffset_cast (theta : Fin 4) (U : ℕ) :
    (((5 - theta.val) * U / 4 : ℕ) : ℤ) = laneOffset U theta + U := by
  have ht : theta.val ≤ 5 := by omega
  rw [laneOffset, Int.natCast_ediv, Nat.cast_mul, Nat.cast_sub ht]
  push_cast
  have he : (5 - (theta.val : ℤ)) * (U : ℤ) =
      (1 - (theta.val : ℤ)) * (U : ℤ) + 4 * (U : ℤ) := by ring
  rw [he]
  omega

private theorem wordForm_eq (p : Grid) (word : List Bool) (actor : ℕ)
    (h : word.length = laneWidth p) :
    wordForm p actor word =
      ((decodeLaneOfWidth p word).getD (zeroLane p)).form actor := by
  unfold wordForm Lane.form
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [chosenWeight, decodeLaneOfWidth, h]

private theorem wordTableSum_eq (p : Grid) (word : List Bool) (actor : ℕ)
    (h : word.length = laneWidth p) :
    wordTableSum p (wordForm p actor word) word =
      (List.ofFn fun k =>
        (((decodeLaneOfWidth p word).getD (zeroLane p)).tableValue actor k).val).sum := by
  unfold wordTableSum
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hi' : i < p.r := by simpa using hi
  let k : Fin p.r := ⟨i, hi'⟩
  have hq : p.primes.getD i 0 = p.prime k := List.getD_eq_getElem _ _ hi'
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, wordForm_eq p word actor h]
  change _ = (((decodeLaneOfWidth p word).getD (zeroLane p)).tableValue actor k).val
  unfold tableWordValue
  dsimp only
  rw [hq, ite_eq_right (p.prime_pos k).ne']
  simp [Lane.tableValue, decodeLaneOfWidth, h, k]

theorem readLaneWord_eq (p : Grid) (word : List Bool) (actor : ℕ)
    (h : word.length = laneWidth p) :
    readLaneWord p actor word = ((decodeLaneOfWidth p word).getD (zeroLane p)).read actor := by
  unfold readLaneWord Lane.read gridMSB
  rw [wordTableSum_eq p word actor h]
  let theta := ((decodeLaneOfWidth p word).getD (zeroLane p)).theta
  have htheta : theta.val = natOfBits (word.take 2) % 4 := by simp [theta, decodeLaneOfWidth, h]
  rw [← htheta]
  have hout : word.getD 2 false = ((decodeLaneOfWidth p word).getD (zeroLane p)).outcome := by
    simp [List.getD, decodeLaneOfWidth, h]
  rw [hout]
  generalize (List.ofFn fun k => (((decodeLaneOfWidth p word).getD (zeroLane p)).tableValue actor k).val).sum = s
  have hres : ((5 - theta.val) * p.U / 4 + s) % p.U =
      res (laneOffset p.U theta + (s : ℤ)) p.U := by
    unfold res
    rw [← Int.ofNat_inj, Int.natCast_emod, Nat.cast_add, natOffset_cast,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast p.U_pos.ne'))]
    rw [show laneOffset p.U theta + (p.U : ℤ) + (s : ℤ) =
      (p.U : ℤ) + (laneOffset p.U theta + (s : ℤ)) by ring]
    simp [Int.add_emod]
  dsimp only
  rw [hres]
private theorem laneWordWeight_binary :
    ComputableInPolyTime (fun x : (ℕ × List Bool) × ℕ =>
      laneWordWeight ⟨x.1.1⟩ x.1.2 x.2)
      (encProd (encProd encUnary encBits) encUnary) encNat := by
  have h := fst (encProd encUnary encBits) encUnary
  have hw := Lib.Efficiency.binary_clog_two.comp (gridQ_binary.comp h.fst')
  have hi := snd (encProd encUnary encBits) encUnary
  exact Lib.Main.natOfBits_polyTime.comp
    (bitsTakeWithInput (bitsDropWithInput h.snd' (unary_add' (const 3) (unary_mul' hi hw))) hw)

theorem laneWordCanonical_polyTime :
    ComputableInPolyTime (fun x : ℕ × List Bool =>
      (List.range x.1).all (fun i => decide (laneWordWeight ⟨x.1⟩ x.2 i < (Grid.mk x.1).Q)))
      (encProd encUnary encBits) encBool := by
  have hb := fst encUnary encBits
  exact allWithInput (range.comp hb) (binary_lt' laneWordWeight_binary
    (gridQ_binary.comp (hb.comp (fst (encProd encUnary encBits) encUnary))))

abbrev encLaneRead : ℕ × ℕ × List Bool ↪ List Bool :=
  encProd encUnary (encProd encNat encBits)

private theorem wordForm_binary :
    ComputableInPolyTime (fun x : ℕ × ℕ × List Bool => wordForm ⟨x.1⟩ x.2.1 x.2.2)
      encLaneRead encNat := by
  have hb := (fst encUnary (encProd encNat encBits)).comp (fst encLaneRead encUnary)
  have hr := (snd encUnary (encProd encNat encBits)).comp (fst encLaneRead encUnary)
  have hi := snd encLaneRead encUnary
  have hw := laneWordWeight_binary.comp ((hb.prod hr.snd').prod hi)
  have hbit := binary_testBit_binary hr.fst' (unary_to_binary.comp hi)
  have hselect := ite' hbit (const 1) (const 0) (encMid := encNat)
  exact binary_sum.comp (mapWithInput (range.comp (fst encUnary (encProd encNat encBits)))
    (binary_mul' (binary_mod' hw (gridQ_binary.comp hb)) hselect))

private theorem tableWordValue_binary :
    ComputableInPolyTime (fun x : (ℕ × ℕ × List Bool) × ℕ =>
      tableWordValue ⟨x.1.1⟩ x.1.2.1 x.1.2.2 x.2)
      (encProd encLaneRead encUnary) encNat := by
  have hx := fst encLaneRead encUnary
  have hb := hx.fst'
  have hr := hx.snd'
  have hi := snd encLaneRead encUnary
  have hp := gridPrimes_unary.comp hb
  have hq := listGetDWithInput hp hi 0
  have hqbin := unary_to_binary.comp hq
  have hy : ComputableInPolyTime (fun x : (ℕ × ℕ × List Bool) × ℕ =>
      if (Grid.mk x.1.1).primes.getD x.2 0 = 0 then 0
      else x.1.2.1 % (Grid.mk x.1.1).primes.getD x.2 0)
      (encProd encLaneRead encUnary) encUnary := by
    have hybin := ite' (hqbin.decide_eq' (const 0)) (const 0) (binary_mod' hr.fst' hqbin)
    simp only [Function.comp_apply, decide_eq_true_eq] at hybin
    refine binary_to_unary_bounded hybin hq ?_
    intro x
    split
    · omega
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›)).le
  have hw := Lib.Efficiency.binary_clog_two.comp (gridQ_binary.comp hb)
  have hu := gridUBits_unary.comp hb
  have hprefix := unary_sum.comp (listTakeWithInput hp hi)
  have hstart := unary_add' (unary_add' (const 3) (unary_mul' hb hw)) (unary_mul' hprefix hu)
  exact binary_mod'
    (Lib.Main.natOfBits_polyTime.comp (bitsTakeWithInput
      (bitsDropWithInput hr.snd' (unary_add' hstart (unary_mul' hy hu))) hu))
    (gridU_binary.comp hb)

private theorem wordTableSum_binary :
    ComputableInPolyTime (fun x : ℕ × ℕ × List Bool => wordTableSum ⟨x.1⟩ x.2.1 x.2.2)
      encLaneRead encNat :=
  binary_sum.comp (mapWithInput (range.comp (gridR_unary.comp
    (fst encUnary (encProd encNat encBits)))) tableWordValue_binary)

/-- The lane reader runs in polynomial time given unary grid dimension and binary actor. -/
theorem readLaneWord_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × List Bool => readLaneWord ⟨x.1⟩ x.2.1 x.2.2)
      encLaneRead encBool := by
  have hb := fst encUnary (encProd encNat encBits)
  have hw := (snd encUnary (encProd encNat encBits)).snd'
  have htheta := binary_mod' (Lib.Main.natOfBits_polyTime.comp
    (bitsTakeWithInput hw (const 2))) (const 4)
  have hU := gridU_binary.comp hb
  have hoff := binary_div' (binary_mul' (binary_sub' (const 5) htheta) hU) (const 4)
  have hsum := wordTableSum_binary.comp (hb.prod (wordForm_binary.prod hw))
  have htop := binary_le' hU (binary_mul' (const 2) (binary_mod' (binary_add' hoff hsum) hU))
  exact bool_xor.comp ((bitsGetDWithInput hw (const 2) false).prod htop)

end LevelledHE.Lib.GSetupAlt
end
