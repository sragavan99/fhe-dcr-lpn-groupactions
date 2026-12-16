module

public import LevelledHE.Lib.GRead.ExpansionWidth
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace LevelledHE.Lib.GRead

open G
open Lib.GLevelled (lane_word_length bundleWord_length)
open P2 (bitNat)

/-- Word address of the first bit of one lane in a gate expansion input. -/
def expansionLaneAddress (laneBytes lane : ℕ) : ℕ := 9 + lane * laneBytes

private theorem bundleWord_get_laneword (p : Grid) (lanes : List (Lane p)) (j bit : ℕ)
    (hj : j < lanes.length) (hbit : bit < laneWidth p) :
    (bundleWord lanes)[j * laneWidth p + bit]? = lanes[j].word[bit]? :=
  List.getElem?_flatMap_mul_add lanes Lane.word (laneWidth p) (fun x _ => lane_word_length x) hj hbit

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
/-- The lane prefix can be read at the same stride on either operand. -/
theorem expansionInput_lane_get (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p)
    (side : Bool) (j : Fin p.c) (bit : ℕ) (hbit : bit < laneWidth p) :
    (gateExpansionInput p F left right).getD
      (expansionLaneAddress (laneWidth p) (bitNat side * p.c + j.val) + bit - 1) 0 =
      bitNat ((gateLaneAt left right (side, j)).word[bit]?.getD false) := by
  let lanes := List.ofFn left ++ List.ofFn right
  have hcat : bundleWord lanes = bundleWord (List.ofFn left) ++ bundleWord (List.ofFn right) :=
    List.flatMap_append
  let i := bitNat side * p.c + j.val
  have hi : i < lanes.length := by
    have hj := j.isLt
    cases side <;> simp only [i, bitNat, Bool.false_eq_true, ↓reduceIte, zero_mul,
      zero_add, one_mul, lanes, List.length_append, List.length_ofFn] <;> omega
  have hget : lanes[i] = gateLaneAt left right (side, j) := by
    cases side
    · have hj : j.val < (List.ofFn left).length := by simpa only [List.length_ofFn] using j.isLt
      simp only [i, lanes, bitNat, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, gateLaneAt]
      rw [List.getElem_append_left hj, List.getElem_ofFn]
    · have hj : (List.ofFn left).length ≤ p.c + j.val := by simp only [List.length_ofFn]; omega
      simp only [i, lanes, bitNat, ↓reduceIte, one_mul, gateLaneAt]
      rw [List.getElem_append_right hj, List.getElem_ofFn]
      congr 1
      ext
      simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  have hread := bundleWord_get_laneword p lanes i bit hi hbit
  rw [hget] at hread
  have hindex : expansionLaneAddress (laneWidth p) i + bit - 1 =
      4 + (4 + (i * laneWidth p + bit)) := by unfold expansionLaneAddress; omega
  rw [hindex, List.getD_eq_getElem?_getD]
  unfold gateExpansionInput
  rw [List.getElem?_append_right (by simp), show 4 + (4 + (i * laneWidth p + bit)) -
    ([p.c, p.r, p.uBits, laneWidth p] : List ℕ).length = 4 + (i * laneWidth p + bit) from by simp,
    List.getElem?_map, List.append_assoc]
  have ht : (gateTruthTable F).length = 4 := rfl
  rw [← hcat, List.getElem?_append_right (by omega), ht, Nat.add_sub_cancel_left, hread]
  cases (gateLaneAt left right (side, j)).word[bit]? <;> rfl

theorem lane_prefix_outcome (p : Grid) (lane : Lane p) :
    lane.word[2]?.getD false = lane.outcome := by
  have hlen : (writeBits 2 lane.theta.val).length = 2 := List.length_ofFn
  unfold Lane.word
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), hlen]
  rfl

theorem lane_prefix_angle (p : Grid) (lane : Lane p) :
    bitNat (lane.word[0]?.getD false) + 2 * bitNat (lane.word[1]?.getD false) = lane.theta.val := by
  have hlen : (writeBits 2 lane.theta.val).length = 2 := List.length_ofFn
  have h (i : ℕ) (hi : i < 2) : lane.word[i]?.getD false = lane.theta.val.testBit i := by
    unfold Lane.word
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by omega)]
    rw [writeBits, List.getElem?_ofFn, dite_eq_left hi]
    rfl
  rw [h 0 (by decide), h 1 (by decide)]
  rcases lane.theta with ⟨n, hn⟩
  change bitNat (n.testBit 0) + 2 * bitNat (n.testBit 1) = n
  interval_cases n <;> decide

theorem grid_uBits_two_le (p : Grid) (hb : 1 ≤ p.b) : 2 ≤ p.uBits := by
  have hr := grid_r_pos p hb
  change 1 < p.uBits
  rw [uBits_eq_clog, Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)]
  norm_num
  omega

theorem grid_four_dvd_U (p : Grid) (hb : 1 ≤ p.b) : 4 ∣ p.U :=
  pow_dvd_pow 2 (grid_uBits_two_le p hb)

private theorem sum_bits {n : ℕ} (x : Fin n → Bool) :
    (∑ i : Fin n, 2 ^ i.val * bitNat (x i)) = Nat.ofBits x := by
  induction n with
  | zero => simp [Nat.ofBits]
  | succ n ih =>
    rw [Nat.ofBits_succ, ← ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Function.comp_apply, pow_succ]
    have hzero : (x 0).toNat = bitNat (x 0) := by cases x 0 <;> rfl
    rw [hzero, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

/-- One grid digit in the assignment mask for the supplied lane and prime indices. -/
def assignmentDigit (mask uBits primes lane k : ℕ) : ℕ :=
  (mask >>> ((lane * primes + k) * uBits)) % 2 ^ uBits

theorem assignmentDigit_eq (p : Grid) (mask : ℕ) (side : Bool) (j : Fin p.c) (k : Fin p.r) :
    assignmentDigit mask p.uBits p.r (bitNat side * p.c + j.val) k.val =
      (List.ofFn fun t : Fin p.uBits =>
        2 ^ t.val * bitNat (mask.testBit (GateVariable.index (p := p) ((side, j), k, t)))).sum := by
  rw [List.sum_ofFn, sum_bits]
  let x := mask >>> (((bitNat side * p.c + j.val) * p.r + k.val) * p.uBits)
  have h (t : Fin p.uBits) : mask.testBit (GateVariable.index (p := p) ((side, j), k, t)) =
      x.testBit t.val := by
    simp [x, GateVariable.index, Nat.testBit_shiftRight, add_comm]
  simp only [h, Nat.ofBits_testBit]
  rfl

/-- The lane's signed quarter-turn offset can be computed in unsigned arithmetic by adding one
full turn before reduction. -/
def expansionOffset (U angle : ℕ) : ℕ := (5 - angle) * (U / 4)

theorem expansionOffset_msb (p : Grid) (hb : 1 ≤ p.b) (theta : Fin 4) (sum : ℕ) :
    ((expansionOffset p.U theta.val + sum) % p.U) / (p.U / 2) =
      bitNat (gridMSB p.U (laneOffset p.U theta + sum)) := by
  have hfour := grid_four_dvd_U p hb
  obtain ⟨a, ha⟩ := hfour
  have hpos : 0 < a := by have hp := p.U_pos; omega
  have he : (expansionOffset p.U theta.val : ℤ) = laneOffset p.U theta + (p.U : ℤ) := by
    unfold expansionOffset laneOffset
    rw [ha, Nat.mul_comm 4 a, Nat.mul_div_cancel _ (by decide)]
    have hθ : theta.val ≤ 5 := by have := theta.isLt; omega
    push_cast [Nat.cast_sub hθ]
    have h₁ : (1 - (theta.val : ℤ)) * ((a : ℤ) * 4) = ((1 - (theta.val : ℤ)) * a) * 4 := by ring
    rw [h₁, Int.mul_ediv_cancel _ (by decide : (4 : ℤ) ≠ 0)]
    ring
  let r := (expansionOffset p.U theta.val + sum) % p.U
  have hr : r = res (laneOffset p.U theta + sum) p.U := by
    have hrI : (r : ℤ) = (laneOffset p.U theta + sum) % (p.U : ℤ) := by
      unfold r
      push_cast only [Int.natCast_emod, Int.natCast_add]
      rw [he, show laneOffset p.U theta + (p.U : ℤ) + (sum : ℤ) =
        laneOffset p.U theta + sum + (p.U : ℤ) by ring, Int.add_emod_right]
    exact congrArg Int.toNat hrI
  have hU : p.U = 2 * (p.U / 2) := by omega
  have hh : 0 < p.U / 2 := by omega
  have hlt : r < p.U := Nat.mod_lt _ p.U_pos
  change r / (p.U / 2) = _
  rw [gridMSB, ← hr]
  by_cases h : p.U ≤ 2 * r
  · have h1 : 1 ≤ r / (p.U / 2) := by rw [Nat.le_div_iff_mul_le hh]; omega
    have h2 : r / (p.U / 2) < 2 := (Nat.div_lt_iff_lt_mul hh).2 (by omega)
    rw [decide_eq_true h]
    change r / (p.U / 2) = 1
    omega
  · rw [decide_eq_false h]
    change r / (p.U / 2) = 0
    exact Nat.div_eq_of_lt (by omega)

end LevelledHE.Lib.GRead

end
