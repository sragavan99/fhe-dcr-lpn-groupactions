module

public import LevelledHE.Statements.lem_bounded_lift
public import LevelledHE.Statements.lem_paillier
public import LevelledHE.Defs.Gates
public import LevelledHE.Lib.Slots.SlotPlaintext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Phase propagation through an identity or NAND slot with good reads. -/

@[expose] public section

namespace LevelledHE.Lib.Slots

open LevelledHE

variable {π : TransitionParams}

private theorem distToInt_add_le (a b : ℝ) : distToInt (a + b) ≤ distToInt a + distToInt b := by
  calc
    _ ≤ |a + b - (↑(round a + round b) : ℝ)| := round_le _ _
    _ = |(a - ↑(round a)) + (b - ↑(round b))| := by push_cast; ring_nf
    _ ≤ _ := abs_add_le _ _

private theorem phase_le_of_distToInt (x y z A B : ℝ)
    (hx : distToInt (x - y) ≤ A) (hy : distToInt (y - z) ≤ B) :
    distToInt (x - z) ≤ A + B := calc
  _ = distToInt ((x - y) + (y - z)) := by rw [sub_add_sub_cancel]
  _ ≤ distToInt (x - y) + distToInt (y - z) := distToInt_add_le _ _
  _ ≤ _ := add_le_add hx hy

private def bitInt (b : Bool) : ℤ := if b then 1 else 0

private noncomputable def bitPhase (b : Bool) : ℝ := (bitInt b : ℝ) / 2

private theorem bitPhase_eq (b : Bool) : bitPhase b = if b then 1 / 2 else 0 := by
  cases b <;> norm_num [bitPhase, bitInt]

private theorem bitPhase_nonneg (b : Bool) : 0 ≤ bitPhase b := by
  cases b <;> norm_num [bitPhase_eq]

private theorem bitPhase_le (b : Bool) : bitPhase b ≤ 1 / 2 := by
  cases b <;> norm_num [bitPhase_eq]

private theorem round_range_of_fraction (x : ℝ) (b : Bool) (hx : 0 ≤ x) (hx' : x < 1) :
    |round (x - bitPhase b)| ≤ 1 := by
  have hlo : (-1 : ℝ) < (round (x - bitPhase b) : ℝ) := by
    have := sub_half_lt_round (x - bitPhase b)
    linarith only [this, hx, bitPhase_le b]
  have hhi : (round (x - bitPhase b) : ℝ) < 2 := by
    have := round_le_add_half (x - bitPhase b)
    linarith only [this, hx', bitPhase_nonneg b]
  have hlo' : (-1 : ℤ) < round (x - bitPhase b) := by exact_mod_cast hlo
  have hhi' : round (x - bitPhase b) < (2 : ℤ) := by exact_mod_cast hhi
  rw [abs_le]
  omega

private theorem decValue_eq_winding (lift : Statements.lem_bounded_lift)
    (paillier : Statements.lem_paillier) (hπ : π.Admissible)
    {key : TransitionKey π} (hk : key.Valid) {c : ℕ} {b : Bool} {E : ℝ}
    (hc : EncryptsBit key.pub.N c b E) (coins : DecCoins π)
    (hr : ∀ (P : π.P) (r : π.R),
      IntervalEvent key r (decRead key.pub (c : ZMod (key.pub.N ^ 2)) P r coins)) :
    ∃ (ζ : ℤ) (ξ : ℝ), |(ζ : ℝ)| ≤ (π.K : ℝ) + 3 ∧
      |ξ| ≤ E + (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2 ∧
      (decValue key.pub c coins (truePoint key.mask) : ℝ) / (key.pub.N : ℝ) ^ 2 =
        (ζ : ℝ) + bitPhase b + ξ := by
  let N := key.pub.N
  let μ := plaintext N c
  have ht : 3 ≤ π.t := by have := hπ.t_ge; omega
  have hNs₀ := (nstar_bounds hπ hk.modulus).1
  have hNsN : (Nstar π.t : ℝ) ≤ N := (nstar_bounds hπ hk.modulus).2
  have hN : 0 < (N : ℝ) := hNs₀.trans_le hNsN
  have hplaintext : IsPlaintext N c μ := by
    obtain ⟨m, hm, -⟩ := (paillier π.t N ht hk.modulus).2.1 hc.1.unit
    exact isPlaintext_plaintext ⟨m, hc.1.unit_spec ▸ hm⟩
  have hμ : (μ : ℝ) < (N : ℝ) := by exact_mod_cast hplaintext.1
  let y := (μ : ℝ) / N - bitPhase b
  have habs : |y - ↑(round y)| ≤ E := by
    simpa only [phaseError, distToInt, ← bitPhase_eq] using hc.2
  have hround : |round y| ≤ 1 :=
    round_range_of_fraction _ b (div_nonneg (by positivity) hN.le)
      ((div_lt_one hN).mpr hμ)
  obtain ⟨k, l, hk₀, hkK, hl, hdec⟩ := (lift π hπ key hk _ hc.1 coins).2 hr
  have hζ : |((l + round y : ℤ) : ℝ)| ≤ (π.K : ℝ) + 3 := by
    have hl' : (|l| : ℝ) ≤ (π.K : ℝ) + 2 := by exact_mod_cast hl
    have hr' : (|round y| : ℝ) ≤ 1 := by exact_mod_cast hround
    rw [Int.cast_add]
    calc
      _ ≤ (|l| : ℝ) + (|round y| : ℝ) := abs_add_le _ _
      _ ≤ _ := by linarith only [hl', hr']
  have hk₀' : 0 ≤ (k : ℝ) := by exact_mod_cast hk₀
  have hkK' : (k : ℝ) ≤ π.K := by exact_mod_cast hkK.le
  have hfrac : (k : ℝ) / N ^ 2 ≤ (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2 := by
    calc
      _ ≤ (π.K : ℝ) / N ^ 2 := div_le_div_of_nonneg_right hkK' (sq_nonneg _)
      _ ≤ _ := by gcongr
  refine ⟨l + round y, y - (round y : ℝ) + (k : ℝ) / N ^ 2, hζ, ?_, ?_⟩
  · calc
      _ ≤ |y - (round y : ℝ)| + |(k : ℝ) / N ^ 2| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (div_nonneg hk₀' (sq_nonneg _))]
        exact add_le_add habs hfrac
  · have hdec' : (decValue key.pub c coins (truePoint key.mask) : ℝ) =
        (N : ℝ) * μ + (k : ℝ) + (l : ℝ) * (N : ℝ) ^ 2 := by
      unfold decValue
      exact_mod_cast hdec
    rw [hdec']
    change ((_ : ℝ) / (N : ℝ) ^ 2) = _
    rw [Int.cast_add]
    rw [show (l : ℝ) + ↑(round y) + bitPhase b + (y - ↑(round y) + (k : ℝ) / N ^ 2) =
      (l : ℝ) + bitPhase b + y + (k : ℝ) / N ^ 2 by ring]
    dsimp only [y]
    field_simp
    ring


private theorem nand_phase_eq (b₁ b₂ : Bool) (ζ₁ ζ₂ : ℤ) (ξ₁ ξ₂ : ℝ) :
    1 / 2 - 2 * (ζ₁ + bitPhase b₁ + ξ₁) * (ζ₂ + bitPhase b₂ + ξ₂) - bitPhase (!(b₁ && b₂)) -
        ((-(2 * ζ₁ * ζ₂ + ζ₁ * bitInt b₂ + ζ₂ * bitInt b₁) : ℤ) : ℝ) =
      -(2 * (ζ₁ + bitPhase b₁) * ξ₂ + 2 * (ζ₂ + bitPhase b₂) * ξ₁ + 2 * ξ₁ * ξ₂) := by
  cases b₁ <;> cases b₂ <;> norm_num [bitPhase, bitInt] <;> ring

private theorem nand_residual_le {K E : ℝ} {ζ₁ ζ₂ : ℤ} {ξ₁ ξ₂ : ℝ} (b₁ b₂ : Bool)
    (hζ₁ : |(ζ₁ : ℝ)| ≤ K + 3) (hζ₂ : |(ζ₂ : ℝ)| ≤ K + 3)
    (hξ₁ : |ξ₁| ≤ E) (hξ₂ : |ξ₂| ≤ E) :
    |2 * (ζ₁ + bitPhase b₁) * ξ₂ + 2 * (ζ₂ + bitPhase b₂) * ξ₁ + 2 * ξ₁ * ξ₂| ≤
      4 * (K + 4) * E + 2 * E ^ 2 := by
  have habs (b : Bool) {ζ : ℤ} (hζ : |(ζ : ℝ)| ≤ K + 3) : |↑ζ + bitPhase b| ≤ K + 4 := by
    have hphase : |bitPhase b| ≤ 1 / 2 := by
      simpa only [abs_of_nonneg (bitPhase_nonneg b)] using bitPhase_le b
    exact (abs_add_le _ _).trans (by linarith only [hζ, hphase])
  have hK₀ := (abs_nonneg _).trans (habs b₁ hζ₁)
  have hE₀ := (abs_nonneg _).trans hξ₁
  have hterm₁ : |2 * (ζ₁ + bitPhase b₁) * ξ₂| ≤ 2 * (K + 4) * E := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
    exact habs b₁ hζ₁
  have hterm₂ : |2 * (ζ₂ + bitPhase b₂) * ξ₁| ≤ 2 * (K + 4) * E := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
    exact habs b₂ hζ₂
  have hterm₃ : |2 * ξ₁ * ξ₂| ≤ 2 * E ^ 2 := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_two]
    calc
      _ = 2 * (|ξ₁| * |ξ₂|) := by ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ |2 * (ζ₁ + bitPhase b₁) * ξ₂ + 2 * (ζ₂ + bitPhase b₂) * ξ₁| + |2 * ξ₁ * ξ₂| :=
      abs_add_le _ _
    _ ≤ (|2 * (ζ₁ + bitPhase b₁) * ξ₂| + |2 * (ζ₂ + bitPhase b₂) * ξ₁|) + |2 * ξ₁ * ξ₂| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by linarith only [hterm₁, hterm₂, hterm₃]

/-- Phase error at a NAND slot, given the rounding estimate and successful interval reads. -/
theorem nand_slot_encryptsBit (lift : Statements.lem_bounded_lift)
    (paillier : Statements.lem_paillier) (hπ : π.Admissible) {key : TransitionKey π} (hk : key.Valid)
    {c₁ c₂ : ℕ} {b₁ b₂ : Bool} {E : ℝ} {coins : SlotCoins π}
    (hc₁ : EncryptsBit key.pub.N c₁ b₁ E) (hc₂ : EncryptsBit key.pub.N c₂ b₂ E)
    (hr : SlotReadsInInterval key coins (.nand c₁ c₂))
    (hu : IsUnit (slotOutput key.pub (.nand c₁ c₂) coins : ZMod (key.pub.N' ^ 2)))
    (hround :
      distToInt ((plaintext key.pub.N' (slotOutput key.pub (.nand c₁ c₂) coins) : ℝ) / key.pub.N' -
          (slotPsi key.pub coins (.nand c₁ c₂) (truePoint key.mask) : ℝ)) ≤
        (numMonomials π : ℝ) / (2 * Nstar π.t)) :
    EncryptsBit key.pub.N' (slotOutput key.pub (.nand c₁ c₂) coins) (!(b₁ && b₂))
      (4 * ((π.K : ℝ) + 4) * (E + (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2) +
        2 * (E + (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2) ^ 2 + (numMonomials π : ℝ) / (2 * Nstar π.t)) := by
  let E' := E + (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2
  obtain ⟨ζ₁, ξ₁, hζ₁, hξ₁, he₁⟩ := decValue_eq_winding lift paillier hπ hk hc₁ (coins 0) hr.1
  obtain ⟨ζ₂, ξ₂, hζ₂, hξ₂, he₂⟩ := decValue_eq_winding lift paillier hπ hk hc₂ (coins 1) hr.2
  have hψ : (slotPsi key.pub coins (.nand c₁ c₂) (truePoint key.mask) : ℝ) =
      1 / 2 - 2 * (ζ₁ + bitPhase b₁ + ξ₁) * (ζ₂ + bitPhase b₂ + ξ₂) := by
    simp only [slotPsi]
    push_cast
    have hmul (a b n : ℝ) : 2 * a * b / n ^ 4 = 2 * (a / n ^ 2) * (b / n ^ 2) := by ring
    rw [hmul, he₁, he₂]
  have hψb : distToInt ((slotPsi key.pub coins (.nand c₁ c₂) (truePoint key.mask) : ℝ) -
      bitPhase (!(b₁ && b₂))) ≤ 4 * ((π.K : ℝ) + 4) * E' + 2 * E' ^ 2 := calc
    _ ≤ |(slotPsi key.pub coins (.nand c₁ c₂) (truePoint key.mask) : ℝ) - bitPhase (!(b₁ && b₂)) -
        ((-(2 * ζ₁ * ζ₂ + ζ₁ * bitInt b₂ + ζ₂ * bitInt b₁) : ℤ) : ℝ)| := round_le _ _
    _ ≤ _ := by
      rw [hψ, nand_phase_eq, abs_neg]
      exact nand_residual_le b₁ b₂ hζ₁ hζ₂ hξ₁ hξ₂
  refine ⟨hu, ?_⟩
  simpa only [phaseError, ← bitPhase_eq, add_comm (numMonomials π / (2 * (Nstar π.t : ℝ)))] using
    phase_le_of_distToInt _ _ _ _ _ hround hψb

/-- Phase error at an identity slot, given the rounding estimate and successful interval reads. -/
theorem id_slot_encryptsBit (lift : Statements.lem_bounded_lift)
    (paillier : Statements.lem_paillier) (hπ : π.Admissible) {key : TransitionKey π} (hk : key.Valid)
    {c : ℕ} {b : Bool} {E : ℝ} {coins : SlotCoins π}
    (hc : EncryptsBit key.pub.N c b E)
    (hr : SlotReadsInInterval key coins (.id c))
    (hu : IsUnit (slotOutput key.pub (.id c) coins : ZMod (key.pub.N' ^ 2)))
    (hround :
      distToInt ((plaintext key.pub.N' (slotOutput key.pub (.id c) coins) : ℝ) / key.pub.N' -
          (slotPsi key.pub coins (.id c) (truePoint key.mask) : ℝ)) ≤
        (numMonomials π : ℝ) / (2 * Nstar π.t)) :
    EncryptsBit key.pub.N' (slotOutput key.pub (.id c) coins) b
      (E + (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2 + (numMonomials π : ℝ) / (2 * Nstar π.t)) := by
  obtain ⟨ζ, ξ, -, hξ, he⟩ := decValue_eq_winding lift paillier hπ hk hc (coins 0) hr
  have hψ : (slotPsi key.pub coins (.id c) (truePoint key.mask) : ℝ) =
      (ζ : ℝ) + bitPhase b + ξ := by
    simpa only [slotPsi, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast] using he
  have hψb : distToInt ((slotPsi key.pub coins (.id c) (truePoint key.mask) : ℝ) -
      bitPhase b) ≤ E + (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2 := calc
    _ ≤ |(slotPsi key.pub coins (.id c) (truePoint key.mask) : ℝ) - bitPhase b - ↑ζ| :=
      round_le _ ζ
    _ ≤ _ := by
      rw [hψ, show (ζ : ℝ) + bitPhase b + ξ - bitPhase b - ↑ζ = ξ by ring]
      exact hξ
  refine ⟨hu, ?_⟩
  simpa only [phaseError, ← bitPhase_eq, add_comm (numMonomials π / (2 * (Nstar π.t : ℝ)))] using
    phase_le_of_distToInt _ _ _ _ _ hround hψb

end LevelledHE.Lib.Slots

end
