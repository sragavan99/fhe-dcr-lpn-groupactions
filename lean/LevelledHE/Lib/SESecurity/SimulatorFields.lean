module

public import LevelledHE.Lib.SESecurity.SimulatorBlocks
public import LevelledHE.Lib.SESecurity.SimulatorInput
public import LevelledHE.Lib.SESecurity.HybridCompose
import LevelledHE.Sanity.Samplers

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib.Circuits SE

/-- The arithmetic input contract used by the simulator. It is available for
every word in the two DDH supports and every tape of the prescribed length. -/
structure ChainInput (p : SE.SchemeParams) (L : ℕ) where
  word : List Bool
  word_width : word.length = 20 * p.t
  tape : Fin (chainStepCoinCount p L) → Bool
  modulus_ok : IsModulus p.t (ddhField p.t word 0)
  residue_lt : ∀ i : Fin 5, i ≠ 0 → ddhField p.t word i < (ddhField p.t word 0) ^ 2

namespace ChainInput

variable {p : SE.SchemeParams} {L : ℕ}

def wires (a : ChainInput p L) : Fin (20 * p.t + chainStepCoinCount p L) → Bool :=
  Fin.append (fun i => a.word.getD i.val false) a.tape

def field (i : Fin 5) (a : ChainInput p L) : ℕ := ddhField p.t a.word i

abbrev modulus : ChainInput p L → ℕ := field 0

theorem modulus_one_lt (a : ChainInput p L) : 1 < a.modulus :=
  one_lt_of_isModulus a.modulus_ok

theorem modulus_sq_lt (a : ChainInput p L) : a.modulus ^ 2 < 2 ^ (4 * p.t) :=
  SECycle.modulus_squared_lt_word_bound a.modulus_ok

theorem modulus_lt (a : ChainInput p L) : a.modulus < 2 ^ (4 * p.t) :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt a.modulus_sq_lt

theorem field_lt (i : Fin 5) (a : ChainInput p L) : a.field i < 2 ^ (4 * p.t) := by
  by_cases h : i = 0
  · exact h ▸ a.modulus_lt
  · exact (a.residue_lt i h).trans a.modulus_sq_lt

/-- Reading a whole slice agrees bit for bit with the corresponding input wires. -/
theorem testBit_slice (word : List Bool) (start k j : ℕ) (h : start + k ≤ word.length) :
    (natOfBits ((word.drop start).take k)).testBit j =
      if j < k then word.getD (start + j) false else false := by
  have hlen : ((word.drop start).take k).length = k := by
    rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  unfold natOfBits
  by_cases hj : j < k
  · have hj' : j < ((word.drop start).take k).length := by rwa [hlen]
    rw [ite_eq_left hj, Nat.testBit_ofBits_lt _ _ hj', List.get_eq_getElem,
      List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by omega)]
  · rw [ite_eq_right hj, Nat.testBit_ofBits_ge]
    omega

private theorem fieldOffset_lt (p : SE.SchemeParams) (i : Fin 5) :
    (i.val + 1) * (4 * p.t) ≤ 20 * p.t := by
  calc
    _ ≤ 5 * (4 * p.t) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by omega

/-- Decode a DDH field and zero-extend it to the arithmetic width, with only wiring. -/
@[no_expose] def fieldBlock (p : SE.SchemeParams) (L : ℕ) (i : Fin 5) :
    WordBlock (wires (p := p) (L := L)) (simWordWidth p.t) (field i) 0 := by
  let read (j : Fin (simWordWidth p.t)) : Fin (20 * p.t + chainStepCoinCount p L) ⊕ Bool :=
    if hj : j.val < 4 * p.t then Sum.inl (Fin.castAdd (chainStepCoinCount p L) ⟨i.val * (4 * p.t) + j.val, by
      have h := fieldOffset_lt p i
      rw [Nat.add_mul i.val 1, Nat.one_mul] at h
      omega⟩) else Sum.inr false
  refine WordBlock.wire read fun a j => ?_
  have hl : i.val * (4 * p.t) + 4 * p.t ≤ a.word.length := by
    rw [a.word_width]
    simpa only [Nat.add_mul, Nat.one_mul] using fieldOffset_lt p i
  simp only [field, ddhField, testBit_slice _ _ _ _ hl, read]
  split
  · rename_i hj
    simp only [Sum.elim_inl, wires, Fin.append_left]
  · rename_i hj
    simp only [Sum.elim_inr, id_eq]

def tapeNumber (start k : ℕ) (a : ChainInput p L) : ℕ :=
  natOfBits (((List.ofFn a.tape).drop start).take k)

theorem tapeNumber_lt (start k : ℕ) (a : ChainInput p L) : a.tapeNumber start k < 2 ^ k := by
  have h := Nat.ofBits_lt_two_pow (((List.ofFn a.tape).drop start).take k).get
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

/-- Zero-extension of a tape slice holding one short exponent. -/
def tapeNumberBlock (p : SE.SchemeParams) (L start k : ℕ)
    (h : start + k ≤ chainStepCoinCount p L) :
    WordBlock (wires (p := p) (L := L)) (simWordWidth p.t) (tapeNumber start k) 0 := by
  let read (j : Fin (simWordWidth p.t)) : Fin (20 * p.t + chainStepCoinCount p L) ⊕ Bool :=
    if hj : j.val < k then Sum.inl (Fin.natAdd (20 * p.t) ⟨start + j.val, by omega⟩)
    else Sum.inr false
  refine WordBlock.wire read fun a j => ?_
  have hl : start + k ≤ (List.ofFn a.tape).length := by simpa only [List.length_ofFn] using h
  simp only [tapeNumber, testBit_slice _ _ _ _ hl, read]
  split
  · rename_i hj
    simp only [Sum.elim_inl, wires, Fin.append_right]
    exact (getD_ofFn a.tape ⟨start + j.val, by omega⟩ false).symm
  · rename_i hj
    simp only [Sum.elim_inr, id_eq]

/-- The disjoint coin slice for one range draw. -/
def rangeTape (start : ℕ) (h : start + cappedRangeCoinCount p.t ≤ chainStepCoinCount p L)
    (a : ChainInput p L) (i : Fin (cappedRangeCoinCount p.t)) : Bool :=
  a.tape ⟨start + i.val, by omega⟩

theorem ofFn_rangeTape (start : ℕ) (h : start + cappedRangeCoinCount p.t ≤ chainStepCoinCount p L)
    (a : ChainInput p L) :
    List.ofFn (rangeTape start h a) = ((List.ofFn a.tape).drop start).take (cappedRangeCoinCount p.t) := by
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_take, List.length_drop]; omega) ?_
  intro i hi hi'
  simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop, rangeTape]

end ChainInput

/-- The capped range program always returns either zero or a successful candidate. -/
theorem cappedRangeWithCoins_lt (t m : ℕ) (hm : 0 < m) (coins : List Bool) :
    cappedRangeWithCoins t m coins < m := by
  unfold cappedRangeWithCoins
  generalize List.range (t ^ 2) = trials
  induction trials with
  | nil => exact hm
  | cons i trials ih =>
    rw [List.findSome?_cons]
    dsimp only
    split_ifs with h
    · exact h
    · exact ih

end LevelledHE.Lib.SESecurity

end
