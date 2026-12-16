module

public import LevelledHE.Lib.Slots.SlotPlaintext
public import LevelledHE.Lib.Transition.SlotPolynomial
public import LevelledHE.Sanity.Gates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rounding error and the exact plaintext of a constant slot on the new dictionary.

Adapted from the first version's `LevelledHE.Lib.Slots.SlotRounding`. -/

@[expose] public section

namespace LevelledHE.Lib.Transition

open LevelledHE Lib.Slots

variable {π : TransitionParams}

private theorem abs_roundDown_sub (q : ℚ) : |(roundDown q : ℝ) - (q : ℝ)| ≤ 1 / 2 := by
  have hlo := (Rat.cast_le_intCast (K := ℝ)).mpr (Int.le_ceil (q - 1 / 2))
  have hhi := (Rat.intCast_lt_cast (K := ℝ)).mpr (Int.ceil_lt_add_one (q - 1 / 2))
  push_cast at hlo hhi
  rw [roundDown, abs_le]
  constructor <;> linarith only [hlo, hhi]

private theorem abs_roundDown_mul_div_sub {N : ℕ} (hpos : 0 < (N : ℝ)) (q : ℚ) :
    |(roundDown ((N : ℚ) * q) : ℝ) / N - (q : ℝ)| ≤ 1 / (2 * (N : ℝ)) := by
  have hcast := abs_roundDown_sub ((N : ℚ) * q)
  push_cast at hcast
  have heq : (roundDown ((N : ℚ) * q) : ℝ) / N - (q : ℝ) =
      ((roundDown ((N : ℚ) * q) : ℝ) - (N : ℝ) * (q : ℝ)) / N := by
    field_simp
  rw [heq, abs_div, abs_of_pos hpos, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right hcast hpos.le

/-- The unit output of a slot has the phase of the slot polynomial within its rounding budget. -/
theorem slot_rounding (lift : Statements.lem_bounded_lift) (paillier : Statements.lem_paillier)
    (hπ : π.Admissible) {key : TransitionKey π} (hk : key.Valid)
    (gate : SlotGate) (coins : SlotCoins π) (hu : gate.OperandsUnits key.pub.N) :
    IsUnit ((slotOutput key.pub gate coins : ℕ) : ZMod (key.pub.N' ^ 2)) ∧
      distToInt ((plaintext key.pub.N' (slotOutput key.pub gate coins) : ℝ) / key.pub.N' -
          (slotPsi key.pub coins gate (truePoint key.mask) : ℝ)) ≤
        (numMonomials π : ℝ) / (2 * Nstar π.t) := by
  classical
  let N := key.pub.N'
  let Ψ := slotPsi key.pub coins gate
  let z := truePoint key.mask
  let s := dictionary π
  let a := fun I => roundDown ((N : ℚ) * mobiusCoeff Ψ I)
  let w := fun I : Finset (Var π) => (if ∀ v ∈ I, z v then 1 else 0 : ℤ)
  let A := ∑ I ∈ s, a I * w I
  let μ := plaintext N (slotOutput key.pub gate coins)
  obtain ⟨hNs₀, hNsN⟩ := nstar_bounds hπ hk.modulus'
  have hN : 0 < (N : ℝ) := hNs₀.trans_le hNsN
  have hNint : 0 < (N : ℤ) := by exact_mod_cast hN
  obtain ⟨hunit, hplain⟩ := slotOutput_plaintext paillier hπ hk gate coins
  have hμ : μ = res A N := by
    rw [show μ = plaintext N (slotOutput key.pub gate coins) from rfl, hplain]
    apply congrArg (fun n => res n N)
    apply Finset.sum_congr rfl
    intro I hI
    rw [slotCoeff, ite_eq_left hI]
  refine ⟨hunit, ?_⟩
  have hres : (μ : ℤ) = A - (N : ℤ) * (A / (N : ℤ)) := by
    rw [hμ, res, Int.toNat_of_nonneg (Int.emod_nonneg _ hNint.ne'), Int.emod_def]
  have hres' : (μ : ℝ) = (A : ℝ) - (N : ℝ) * ((A / (N : ℤ) : ℤ) : ℝ) := by exact_mod_cast hres
  have hΨ : (Ψ z : ℝ) = ∑ I ∈ s, ((mobiusCoeff Ψ I : ℚ) : ℝ) * (w I : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (slotPsi_eq_sum lift hπ hk coins gate hu)
    push_cast at h
    simpa only [Ψ, s, w, Int.cast_ite, Int.cast_zero, Int.cast_one, apply_ite, Rat.cast_one, Rat.cast_zero] using h
  have hround : (μ : ℝ) / N - (Ψ z : ℝ) - (↑(-(A / (N : ℤ))) : ℝ) =
      ∑ I ∈ s, ((a I : ℝ) / N - ((mobiusCoeff Ψ I : ℚ) : ℝ)) * (w I : ℝ) := by
    have hsplit : (μ : ℝ) / N - (↑(-(A / (N : ℤ))) : ℝ) = (A : ℝ) / N := by
      rw [hres', Int.cast_neg]
      field_simp
      ring
    rw [sub_right_comm, hsplit, hΨ]
    dsimp only [A]
    push_cast
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  change distToInt ((μ : ℝ) / N - (Ψ z : ℝ)) ≤ _
  calc
    _ ≤ |(μ : ℝ) / N - (Ψ z : ℝ) - (↑(-(A / (N : ℤ))) : ℝ)| := round_le _ _
    _ = |∑ I ∈ s, ((a I : ℝ) / N - ((mobiusCoeff Ψ I : ℚ) : ℝ)) * (w I : ℝ)| := by rw [hround]
    _ ≤ ∑ I ∈ s, |((a I : ℝ) / N - ((mobiusCoeff Ψ I : ℚ) : ℝ)) * (w I : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _I ∈ s, 1 / (2 * (Nstar π.t : ℝ)) := by
      apply Finset.sum_le_sum
      intro I _
      have hI := abs_roundDown_mul_div_sub hN (mobiusCoeff Ψ I)
      have hterm : |((a I : ℝ) / N - ((mobiusCoeff Ψ I : ℚ) : ℝ)) * (w I : ℝ)| ≤
          1 / (2 * (N : ℝ)) := by
        by_cases h : ∀ v ∈ I, z v
        · simpa only [w, ite_eq_left h, Int.cast_one, mul_one] using hI
        · simp only [w, ite_eq_right h, Int.cast_zero, mul_zero, abs_zero]
          positivity
      exact hterm.trans (by gcongr)
    _ = (numMonomials π : ℝ) / (2 * Nstar π.t) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change (numMonomials π : ℝ) * _ = _
      ring

private theorem roundDown_nat_half (N : ℕ) :
    roundDown ((N : ℚ) * (1 / 2)) = ((N / 2 : ℕ) : ℤ) := by
  have hdiv : (2 : ℚ) * ((N / 2 : ℕ) : ℚ) + ((N % 2 : ℕ) : ℚ) = N := by
    exact_mod_cast (show 2 * (N / 2) + N % 2 = N by omega)
  have hmod : ((N % 2 : ℕ) : ℚ) ≤ 1 := by
    exact_mod_cast (show N % 2 ≤ 1 by omega)
  have hmod₀ : 0 ≤ ((N % 2 : ℕ) : ℚ) := by positivity
  rw [roundDown, Int.ceil_eq_iff, Int.cast_natCast]
  constructor <;> linarith only [hdiv, hmod, hmod₀]

/-- Constant slots encrypt exactly the ordinary integer encoding of their bit. -/
theorem const_slot_encryptsBit (paillier : Statements.lem_paillier) (hπ : π.Admissible)
    {key : TransitionKey π} (hk : key.Valid) (b : Bool) (coins : SlotCoins π) :
    plaintext key.pub.N' (slotOutput key.pub (.const b) coins) =
        (if b then key.pub.N' / 2 else 0) ∧
      EncryptsBit key.pub.N' (slotOutput key.pub (.const b) coins) b
        (1 / (2 * (Nstar π.t : ℝ))) := by
  let N := key.pub.N'
  let s := dictionary π
  let q : ℚ := if b then 1 / 2 else 0
  let m : ℕ := if b then N / 2 else 0
  have hΨ : slotPsi key.pub coins (.const b) = fun _ => q := rfl
  obtain ⟨hNs₀, hNsN⟩ := nstar_bounds hπ hk.modulus'
  have hN : 0 < (N : ℝ) := hNs₀.trans_le hNsN
  have hNnat : 0 < N := by exact_mod_cast hN
  have hm : m < N := by
    cases b <;> simp [m, hNnat, Nat.div_lt_self hNnat]
  have he : roundDown ((N : ℚ) * q) = (m : ℤ) := by
    cases b with
    | false => norm_num [m, q, roundDown]
    | true => exact roundDown_nat_half N
  obtain ⟨hunit, hplain⟩ := slotOutput_plaintext paillier hπ hk (.const b) coins
  have hμ : plaintext N (slotOutput key.pub (.const b) coins) =
      res (∑ I ∈ s, roundDown ((N : ℚ) * (if I = ∅ then q else 0)) *
        (if ∀ v ∈ I, truePoint key.mask v then 1 else 0)) N := by
    rw [hplain]
    apply congrArg (fun n => res n N)
    apply Finset.sum_congr rfl
    intro I hI
    rw [slotCoeff, ite_eq_left hI, hΨ, Sanity.Gates.mobiusCoeff_const]
  have hsum :
      (∑ I ∈ s, roundDown ((N : ℚ) * (if I = ∅ then q else 0)) *
        (if ∀ v ∈ I, truePoint key.mask v then 1 else 0)) = (m : ℤ) := by
    rw [Finset.sum_eq_single ∅]
    · simp [he]
    · intro I _ hne
      norm_num [hne, roundDown]
    · intro hnone
      exact False.elim (hnone (by simp [s, dictionary]))
  have hres : res (m : ℤ) N = m := by
    rw [res, ← Int.natCast_emod, Nat.mod_eq_of_lt hm, Int.toNat_natCast]
  rw [hsum, hres] at hμ
  refine ⟨hμ, hunit, ?_⟩
  change distToInt ((plaintext N (slotOutput key.pub (.const b) coins) : ℝ) / N -
    (if b then 1 / 2 else 0)) ≤ _
  rw [hμ]
  cases b with
  | false =>
    simp only [m, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div, sub_zero,
      distToInt, round_zero, Int.cast_zero, abs_zero]
    positivity
  | true =>
    have hdiv : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) = N := by
      exact_mod_cast (show 2 * (N / 2) + N % 2 = N by omega)
    have hmod : ((N % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (show N % 2 ≤ 1 by omega)
    change distToInt (((N / 2 : ℕ) : ℝ) / N - 1 / 2) ≤ _
    have heq : ((N / 2 : ℕ) : ℝ) / N - 1 / 2 = -(((N % 2 : ℕ) : ℝ) / (2 * N)) := by
      field_simp
      linarith only [hdiv]
    calc
      _ ≤ |((N / 2 : ℕ) : ℝ) / N - 1 / 2 - ((0 : ℤ) : ℝ)| := round_le _ _
      _ = ((N % 2 : ℕ) : ℝ) / (2 * N) := by
        rw [Int.cast_zero, sub_zero, heq, abs_neg, abs_of_nonneg (by positivity)]
      _ ≤ 1 / (2 * (N : ℝ)) := div_le_div_of_nonneg_right hmod (by positivity)
      _ ≤ _ := by gcongr

end LevelledHE.Lib.Transition

end
