module

public import LevelledHE.Defs.SE.SlotMachines
import LevelledHE.Lib.Costs.CoefficientBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.Rat.Cast.Defs

@[expose] public section

open Cslib Cslib.Encoding Turing.MultiTapeTM
open scoped BigOperators

namespace LevelledHE.Lib.SECircuit

structure SlotBounds (π : SE.TransitionParams) (b : ℕ) : Prop where
  vars : π.ell ≤ b
  checksum : π.T ≤ b
  crt : π.P.card ≤ b
  fields : π.R.card ≤ b
  field : ∀ r : π.R, 0 < (r : ℕ) ∧ (r : ℕ) ≤ b ∧ π.W r ≤ b

def residueExponent (b : ℕ) : ℕ := (b + 1) ^ 2 + 7 * b + 1
def decExponent (b : ℕ) : ℕ := residueExponent b * b + 6 * b + 2
def pointExponent (b : ℕ) : ℕ := 2 * decExponent b + 8 * b + 4

/-- The affine read has at most one centred term and one bounded lift for each bit. -/
theorem liftedValue_bound {π : SE.TransitionParams} (r : ℕ) (hr : 0 < r)
    (w : Fin (π.ell + 1) → ℕ) (coins : SE.ReadCoins π r) (z : SE.Var π → Bool) :
    (SE.liftedValue r w coins z).natAbs ≤ (π.ell + 1) * r := by
  let : NeZero r := ⟨hr.ne'⟩
  have hsum :
      (∑ i : SE.Var π, if z i then liftCoeff r (w i.succ % r) (coins i).val else 0).natAbs ≤
        π.ell * r := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : SE.Var π, r := by
        refine Finset.sum_le_sum fun i _ => ?_
        split
        · have hmod : w i.succ % r < r := Nat.mod_lt _ hr
          unfold liftCoeff
          split <;> omega
        · simp
      _ = π.ell * r := by simp
  unfold SE.liftedValue
  refine (Int.natAbs_add_le _ _).trans ?_
  calc
    _ ≤ r + π.ell * r :=
      Nat.add_le_add ((ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)) hsum
    _ = _ := by ring

private theorem inverseResidue_lt {N c : ℕ} (hN : 0 < N) :
    SE.inverseResidue N c < N ^ 2 := by
  let : NeZero (N ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
  unfold SE.inverseResidue
  split
  · rw [TransitionAlt.invNat_eq]
    exact ZMod.val_lt _
  · exact Nat.pow_pos hN

/-- Pointwise integer bounds from the affine and Newton bounds used in Part I. -/
theorem decPolyValue_bound {π : SE.TransitionParams} {b : ℕ} (h : SlotBounds π b)
    (pub : SE.TransitionPublic π) (hN : 0 < pub.N) (hsize : pub.N ^ 2 ≤ 2 ^ (4 * b))
    (c : SE.Pair) (coins : SE.DecCoins π) (z : SE.Var π → Bool) :
    (SE.decPolyValue pub c coins z).natAbs ≤ 2 ^ decExponent b := by
  unfold SE.decPolyValue
  let e := residueExponent b * b + 4 * b
  have hterm (P : π.P) (s : ℕ) :
      ((SE.tab π pub.N P s : ℤ) *
        ∏ r : π.R, residueValue r (s % r) (π.W r)
          (SE.liftedValue r (SE.checksumWeights π pub.N c P) (coins P r) z)).natAbs ≤ 2 ^ e := by
    have htab : SE.tab π pub.N P s < pub.N ^ 2 := Nat.mod_lt _ (Nat.pow_pos hN)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_prod]
    have hprod :
        (∏ r : π.R, (residueValue r (s % r) (π.W r)
          (SE.liftedValue r (SE.checksumWeights π pub.N c P) (coins P r) z)).natAbs) ≤
          2 ^ (residueExponent b * b) := by
      calc
        _ ≤ ∏ _r : π.R, 2 ^ residueExponent b := by
          apply Finset.prod_le_prod
          intro r _
          obtain ⟨hr, hrb, hw⟩ := h.field r
          have hread := liftedValue_bound r hr (SE.checksumWeights π pub.N c P) (coins P r) z
          have hb : (π.ell + 1) * r ≤ (b + 1) ^ 2 := by
            rw [pow_two]
            exact Nat.mul_le_mul (Nat.add_le_add_right h.vars 1) (hrb.trans (Nat.le_succ _))
          refine (Costs.natAbs_residueValue_le _ _ _ _).trans ?_
          exact Nat.pow_le_pow_right (by decide)
            (Nat.add_le_add_right (Nat.add_le_add (hread.trans hb) (Nat.mul_le_mul_left 7 hw)) 1)
        _ ≤ _ := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h.fields)
    have ht := Nat.mul_le_mul (htab.le.trans hsize) hprod
    simpa only [e, Nat.add_comm (residueExponent b * b), pow_add] using ht
  have hbyP (P : π.P) :
      (∑ s ∈ Finset.range (π.T + 1), (SE.tab π pub.N P s : ℤ) *
        ∏ r : π.R, residueValue r (s % r) (π.W r)
          (SE.liftedValue r (SE.checksumWeights π pub.N c P) (coins P r) z)).natAbs ≤
            2 ^ (e + b + 1) := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _s ∈ Finset.range (π.T + 1), 2 ^ e := Finset.sum_le_sum fun s _ => hterm P s
      _ = (π.T + 1) * 2 ^ e := by simp
      _ ≤ _ := by
        rw [show e + b + 1 = (b + 1) + e by omega, pow_add 2 (b + 1) e]
        exact Nat.mul_le_mul_right _ ((Nat.add_le_add_right h.checksum 1).trans
          (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le)
  refine (Int.natAbs_sub_le _ _).trans ?_
  simp only [Int.natAbs_natCast]
  have hs :
      (∑ P : π.P, ∑ s ∈ Finset.range (π.T + 1), (SE.tab π pub.N P s : ℤ) *
        ∏ r : π.R, residueValue r (s % r) (π.W r)
          (SE.liftedValue r (SE.checksumWeights π pub.N c P) (coins P r) z)).natAbs ≤
            2 ^ (e + b + 1 + b) := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _P : π.P, 2 ^ (e + b + 1) := Finset.sum_le_sum fun P _ => hbyP P
      _ = π.P.card * 2 ^ (e + b + 1) := by simp
      _ ≤ _ := by
        rw [show e + b + 1 + b = b + (e + b + 1) by omega, pow_add 2 b (e + b + 1)]
        exact Nat.mul_le_mul_right _ (h.crt.trans (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le)
  have hInv : SE.inverseResidue pub.N π.Q ≤ 2 ^ (e + b + 1 + b) :=
    ((inverseResidue_lt hN).le.trans hsize).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega))
  have hfinal := Nat.add_le_add hs hInv
  rw [← Nat.mul_two, ← pow_succ] at hfinal
  rw [show decExponent b = e + b + 1 + b + 1 by unfold decExponent e; omega]
  exact hfinal

noncomputable def pointNum {π : SE.TransitionParams} (pub : SE.TransitionPublic π)
    (coins : SE.SlotCoins π) (gate : SE.SlotGate) (z : SE.Var π → Bool) : ℤ :=
  match gate with
  | .nand c₁ c₂ =>
    (pub.N : ℤ) ^ 4 - 4 * (SE.decPolyValue pub c₁ (coins 0) z * SE.decPolyValue pub c₂ (coins 1) z)
  | .id c => 2 * (pub.N : ℤ) ^ 2 * SE.decPolyValue pub c (coins 0) z
  | .const bit => if bit then (pub.N : ℤ) ^ 4 else 0

theorem slotPsi_fraction {π : SE.TransitionParams} (pub : SE.TransitionPublic π)
    (hN : pub.N ≠ 0) (coins : SE.SlotCoins π) (gate : SE.SlotGate) (z : SE.Var π → Bool) :
    SE.slotPsi pub coins gate z = (pointNum pub coins gate z : ℚ) / (2 * (pub.N : ℚ) ^ 4) := by
  have hq : (pub.N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  cases gate with
  | nand c₁ c₂ =>
    simp only [pointNum, SE.slotPsi]
    push_cast
    field_simp
    ring
  | id c =>
    simp only [pointNum, SE.slotPsi]
    push_cast
    field_simp
  | const bit =>
    cases bit
    · simp [pointNum, SE.slotPsi]
    · simp only [pointNum, SE.slotPsi, ite_true]
      push_cast
      field_simp [hq]

theorem slotCoeff_fraction {π : SE.TransitionParams} (pub : SE.TransitionPublic π)
    (hN : pub.N ≠ 0) (coins : SE.SlotCoins π) (gate : SE.SlotGate)
    (I : Finset (SE.Var π)) (hI : I ∈ SE.dictionary π) :
    SE.slotCoeff pub gate coins I =
      ((mobiusCoeff (pointNum pub coins gate) I : ℤ) : ℚ) / (2 * (pub.N : ℚ) ^ 4) := by
  simp only [SE.slotCoeff, ite_eq_left hI, mobiusCoeff, slotPsi_fraction pub hN]
  push_cast
  simp only [← mul_div_assoc, Finset.sum_div]

private theorem pointNum_bound {π : SE.TransitionParams} {b : ℕ} (h : SlotBounds π b)
    (pub : SE.TransitionPublic π) (hN : 0 < pub.N) (hsize : pub.N ^ 2 ≤ 2 ^ (4 * b))
    (coins : SE.SlotCoins π) (gate : SE.SlotGate) (z : SE.Var π → Bool) :
    (pointNum pub coins gate z).natAbs ≤ 2 ^ pointExponent b := by
  have hz (i : Fin 2) (c : SE.Pair) := decPolyValue_bound h pub hN hsize c (coins i) z
  have hN4 : pub.N ^ 4 ≤ 2 ^ (8 * b) := by
    rw [show 4 = 2 * 2 by decide, pow_mul, show 8 * b = 4 * b * 2 by omega, pow_mul]
    exact Nat.pow_le_pow_left hsize _
  cases gate with
  | nand c₁ c₂ =>
    unfold pointNum
    refine (Int.natAbs_sub_le _ _).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hterm := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (hz 0 c₁) (hz 1 c₂))
    have hterm' : 4 * (2 ^ decExponent b * 2 ^ decExponent b) ≤
        2 ^ (2 * decExponent b + 8 * b + 3) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    unfold pointExponent
    rw [show 2 * decExponent b + 8 * b + 4 = (2 * decExponent b + 8 * b + 3) + 1 by omega,
      pow_succ (2 : ℕ) (2 * decExponent b + 8 * b + 3), Nat.mul_two]
    exact Nat.add_le_add (hN4.trans (Nat.pow_le_pow_right (by decide) (by omega))) (hterm.trans hterm')
  | id c =>
    unfold pointNum
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hterm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hsize) (hz 0 c)
    apply hterm.trans
    rw [show (2 : ℕ) * 2 ^ (4 * b) = 2 ^ (4 * b + 1) by rw [pow_succ, Nat.mul_comm], ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold pointExponent; omega)
  | const bit =>
    have hh := hN4.trans (Nat.pow_le_pow_right (by decide) (show 8 * b ≤ pointExponent b by
      unfold pointExponent; omega))
    cases bit <;> simp [pointNum, hh]

private theorem fraction_bits (a : ℤ) (D e : ℕ) (hD : 0 < D) (ha : a.natAbs ≤ 2 ^ e) :
    let q := (a : ℚ) / D
    q.den ∣ D ∧ (encIntBin q.num).length ≤ e + 2 := by
  change ((a : ℚ) / (D : ℚ)).den ∣ D ∧
    (encIntBin ((a : ℚ) / (D : ℚ)).num).length ≤ e + 2
  rw [show (a : ℚ) / (D : ℚ) = Rat.divInt a (D : ℤ) by simp [Rat.divInt_eq_div]]
  refine ⟨by exact_mod_cast Rat.den_dvd a (D : ℤ), ?_⟩
  have hz : (Rat.divInt a (D : ℤ)).num.natAbs ≤ 2 ^ e := by
    rw [Rat.num_divInt, Int.sign_eq_one_of_pos (by exact_mod_cast hD), one_mul]
    exact (Int.natAbs_ediv_le_natAbs _ _).trans ha
  rw [length_encIntBin]
  have hs := Nat.size_le.mpr (hz.trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self e)))
  omega

private theorem exponent_lt {π : SE.TransitionParams} (pub : SE.TransitionPublic π)
    (hN : 0 < pub.N) (gate : SE.SlotGate) (coins : SE.SlotCoins π) (I : Finset (SE.Var π)) :
    SE.slotExponent pub gate coins I < pub.N := by
  unfold SE.slotExponent res
  exact Int.toNat_lt_of_ne_zero hN.ne' |>.2 (Int.emod_lt_of_pos _ (by exact_mod_cast hN))

theorem slotBits {π : SE.TransitionParams} {b : ℕ} (h : SlotBounds π b)
    (pub : SE.TransitionPublic π) (hN : 0 < pub.N) (hsize : pub.N ^ 2 ≤ 2 ^ (4 * b))
    (gate : SE.SlotGate) (coins : SE.SlotCoins π) (I : Finset (SE.Var π))
    (hI : I ∈ SE.dictionary π) :
    let small : ℚ → Prop := fun q =>
      q.den ∣ 2 * pub.N ^ 4 ∧ (encIntBin q.num).length ≤ b + pointExponent b + 2
    small (SE.slotPsi pub coins gate (indicatorPoint I)) ∧
      small (SE.slotCoeff pub gate coins I) ∧ SE.slotExponent pub gate coins I < pub.N := by
  have hD : 0 < 2 * pub.N ^ 4 := by positivity
  have hf : ((2 * pub.N ^ 4 : ℕ) : ℚ) = 2 * (pub.N : ℚ) ^ 4 := by push_cast; rfl
  have hb (z : SE.Var π → Bool) := pointNum_bound h pub hN hsize coins gate z
  have hcard : I.card ≤ b := (Finset.card_le_univ I).trans (by simpa using h.vars)
  have hM := Costs.natAbs_mobiusCoeff_le I (fun J _ => hb (indicatorPoint J))
  refine ⟨?_, ?_, exponent_lt pub hN gate coins I⟩
  · rw [slotPsi_fraction pub hN.ne', ← hf]
    exact fraction_bits _ _ _ hD
      ((hb (indicatorPoint I)).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · rw [slotCoeff_fraction pub hN.ne' coins gate I hI, ← hf]
    exact fraction_bits _ _ _ hD (hM.trans (by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcard)))

end LevelledHE.Lib.SECircuit

end
