module

public import LevelledHE.Defs.G.Gate
import LevelledHE.Lib.GRead.GridBounds
import LevelledHE.Proofs.lem_g_binary
import LevelledHE.Sanity.Transition
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Polynomial and residue interpretations of formal gate bits -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G MvPolynomial
open scoped BigOperators

/-- Interpret a Boolean bit in the field used for the gate expansion. -/
def gateBitScalar (b : Bool) : ZMod 2 := if b then 1 else 0

theorem gateBitScalar_xor (a b : Bool) :
    gateBitScalar (a ^^ b) = gateBitScalar a + gateBitScalar b := by
  cases a <;> cases b <;> decide

private abbrev LaneSlot (p : Grid) := Bool × Fin p.c

private def outerGate {p : Grid} (F : Bool → Bool → Bool) (assign : LaneSlot p → Bool) : Bool :=
  F (majorityBit (List.ofFn fun i : Fin p.c => assign (false, i)))
    (majorityBit (List.ofFn fun i : Fin p.c => assign (true, i)))

private def laneVote {p : Grid} (left right : Fin p.c → Lane p)
    (assign : GateVariable p → Bool) (pos : LaneSlot p) : Bool :=
  let lane := gateLaneAt left right pos
  lane.outcome ^^ gridMSB p.U (laneOffset p.U lane.theta +
    ((List.ofFn fun k : Fin p.r =>
      (List.ofFn fun t : Fin p.uBits => 2 ^ t.val * P2.bitNat (assign (pos, k, t))).sum).sum : ℕ))

private theorem formalRead_eq_outer {p : Grid} (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) (assign : GateVariable p → Bool) :
    gateFormalRead F left right assign = outerGate (p := p) F (laneVote left right assign) := rfl

private theorem gridMSB_offset_res (U : ℕ) (hU : 0 < U) (offset : ℤ) (n : ℕ) :
    gridMSB U (offset + (n : ℤ)) = gridMSB U ((res offset U + n : ℕ) : ℤ) := by
  have hu : (0 : ℤ) < U := by exact_mod_cast hU
  have hcast : ((res offset U : ℕ) : ℤ) = offset % (U : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hu.ne')
  unfold gridMSB
  apply congrArg (fun r : ℕ => decide (U ≤ 2 * r))
  unfold res
  rw [Nat.cast_add, show (((offset % (U : ℤ)).toNat : ℕ) : ℤ) = offset % (U : ℤ) from hcast,
    Int.emod_add_emod]

private noncomputable def localGatePolynomial {p : Grid} (left right : Fin p.c → Lane p)
    (pos : LaneSlot p) : MvPolynomial (GateVariable p) (ZMod 2) :=
  let lane := gateLaneAt left right pos
  let offset := res (laneOffset p.U lane.theta) p.U
  C (gateBitScalar lane.outcome) + rename (fun bit => (pos, bit))
    (binaryTopPolynomial (Fin p.r) p.uBits offset)

private theorem laneVote_polynomial (p : Grid) (hp : 1 ≤ p.b) (left right : Fin p.c → Lane p)
    (pos : LaneSlot p) :
    (localGatePolynomial left right pos).totalDegree ≤ p.U / 2 ∧
      ∀ assign, boolEval assign (localGatePolynomial left right pos) =
        gateBitScalar (laneVote left right assign pos) := by
  let lane := gateLaneAt left right pos
  let offset := res (laneOffset p.U lane.theta) p.U
  have hU : 0 < p.U := by simp [Grid.U]
  have hoffset : offset < p.U := by
    change (laneOffset p.U lane.theta % (p.U : ℤ)).toNat < p.U
    have hu : (0 : ℤ) < p.U := by exact_mod_cast hU
    exact (Int.toNat_lt_toNat hu).mpr (Int.emod_lt_of_pos _ hu)
  obtain ⟨hdegree, hvalue⟩ := lem_g_binary (Fin p.r) p.uBits offset
    (GRead.grid_uBits_pos p hp) hoffset
  constructor
  · unfold localGatePolynomial
    exact (totalDegree_add _ _).trans (max_le (by simp)
      ((totalDegree_rename_le _ _).trans hdegree))
  · intro assign
    have he := hvalue (fun v => assign (pos, v))
    change boolEval (fun v => assign (pos, v)) (binaryTopPolynomial (Fin p.r) p.uBits offset) = _ at he
    simp only [localGatePolynomial, boolEval, map_add, eval_C, eval_rename, Function.comp_def]
    change gateBitScalar lane.outcome +
      boolEval (fun v => assign (pos, v)) (binaryTopPolynomial (Fin p.r) p.uBits offset) = _
    rw [he, laneVote, gateBitScalar_xor, gridMSB_offset_res p.U hU]
    simp only [List.sum_ofFn, gateBitScalar, Grid.U]
    rfl

private noncomputable def substitutedGate {p : Grid} (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) : MvPolynomial (GateVariable p) (ZMod 2) :=
  ∑ s : Finset (LaneSlot p), C (mobiusCoeff (gateBitScalar ∘ outerGate (p := p) F) s) *
    ∏ pos ∈ s, localGatePolynomial left right pos

/-- The formal gate read is a Boolean evaluation of a polynomial of degree at most `cU`. -/
theorem gateFormalRead_polynomial (p : Grid) (hp : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) :
    ∃ P : MvPolynomial (GateVariable p) (ZMod 2), P.totalDegree ≤ p.c * p.U ∧
      ∀ assign, boolEval assign P = gateBitScalar (gateFormalRead F left right assign) := by
  classical
  refine ⟨substitutedGate F left right, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro s _
    refine (totalDegree_mul _ _).trans ?_
    simp only [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ s, p.U / 2 := Finset.sum_le_sum (fun pos _ => (laneVote_polynomial p hp left right pos).1)
      _ = s.card * (p.U / 2) := by simp
      _ ≤ (2 * p.c) * (p.U / 2) := by
        apply Nat.mul_le_mul_right
        simpa using Finset.card_le_univ s
      _ ≤ p.c * p.U := by
        rw [mul_comm 2 p.c, Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        omega
  · intro assign
    rw [formalRead_eq_outer]
    have h := Sanity.Transition.boolEval_multilinearOf_eq (gateBitScalar ∘ outerGate (p := p) F)
      (laneVote left right assign)
    simp only [Function.comp_apply] at h
    rw [← h]
    simp only [substitutedGate, multilinearOf, boolEval, monomialOf, map_sum, map_mul, eval_C,
      map_prod, eval_X]
    apply Finset.sum_congr rfl
    intro s _
    apply congrArg (fun z => mobiusCoeff (gateBitScalar ∘ outerGate (p := p) F) s * z)
    apply Finset.prod_congr rfl
    intro pos _
    exact (laneVote_polynomial p hp left right pos).2 assign

private theorem word_sum_testBit (n m : ℕ) (hm : m < 2 ^ n) :
    ∑ i : Fin n, 2 ^ i.val * P2.bitNat (m.testBit i.val) = m := by
  induction n generalizing m with
  | zero => simp at hm; simp [hm]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hdiv : m / 2 < 2 ^ n := by rw [pow_succ'] at hm; omega
    have hih := ih (m / 2) hdiv
    have hshift (i : Fin n) :
        2 ^ i.succ.val * P2.bitNat (m.testBit i.succ.val) =
          2 * (2 ^ i.val * P2.bitNat ((m / 2).testBit i.val)) := by
      simp only [Fin.val_succ, pow_succ', Nat.testBit_div_two, Nat.mul_assoc]
    simp only [hshift, ← Finset.mul_sum, hih, Fin.val_zero, pow_zero, one_mul, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · simp [h0, P2.bitNat]; omega
    · simp [h1, P2.bitNat]; omega

theorem gateFormalRead_actor (p : Grid) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) (actor : ℕ) :
    gateFormalRead F left right (gateVariableValue left right actor) = gateRead F left right actor := by
  have hsum (pos : LaneSlot p) (k : Fin p.r) :
      ((List.ofFn fun t : Fin p.uBits => 2 ^ t.val *
        P2.bitNat (gateVariableValue left right actor (pos, k, t))).sum) =
        ((gateLaneAt left right pos).tableValue actor k).val := by
    rw [List.sum_ofFn]
    exact word_sum_testBit _ _ ((gateLaneAt left right pos).tableValue actor k).isLt
  simp only [gateFormalRead, gateRead, hsum, gateLaneAt, readLaneMajority, List.map_ofFn,
    Function.comp_def, Bool.false_eq_true, ite_false, ite_true, Lane.read]

theorem gateVariableValue_eq_predicate {p : Grid} (left right : Fin p.c → Lane p)
    (actor : ℕ) (v : GateVariable p) :
    gateVariableValue left right actor v =
      ((gateLaneAt left right v.1).predicate v.2.1 v.2.2).eval actor := by
  let lane := gateLaneAt left right v.1
  let k := v.2.1
  have hsum :
      (List.ofFn fun i => ((lane.weights i).val : ℤ) * (P2.bitNat (actor.testBit i.val) : ℤ)).sum =
        (lane.form actor : ℤ) := by
    simp only [Lane.form, List.sum_ofFn, Nat.cast_sum, Nat.cast_mul]
  simp only [gateVariableValue, Lane.tableValue, Lane.predicate, ResiduePredicate.eval,
    ← show lane = gateLaneAt left right v.1 from rfl, ← show k = v.2.1 from rfl, hsum,
    res, ← Int.natCast_emod, Int.toNat_natCast, dite_eq_left (Nat.mod_lt _ (p.prime_pos k))]

end LevelledHE.Lib.GInfraAlt
end
