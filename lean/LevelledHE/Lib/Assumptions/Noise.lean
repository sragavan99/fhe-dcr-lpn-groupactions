module

public import LevelledHE.Defs.Assumptions
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp

/-! The coordinate masses and change of rate in paper-v2 `def:replacement-noise`. -/

@[expose] public section

namespace LevelledHE.Lib.Assumptions
open Cslib.Probability

theorem rate_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (rate x : ℝ) = x := by
  simp [rate, Set.projIcc, h0, h1]

theorem card_erase_zero (r : ℕ) [NeZero r] :
    ((Finset.univ : Finset (ZMod r)).erase 0).card = r - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

theorem uniformOfFintype_apply_toReal' {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    ((PMF.uniformOfFintype α) a).toReal = (Fintype.card α : ℝ)⁻¹ := by
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- `uniformNonzero r`: mass `0` at `0` and `1/(r-1)` elsewhere. -/
theorem uniformNonzero_apply_toReal (r : ℕ) [NeZero r] (hr : 2 ≤ r) (a : ZMod r) :
    (uniformNonzero r a).toReal = if a = 0 then 0 else 1 / ((r : ℝ) - 1) := by
  have hne : ((Finset.univ : Finset (ZMod r)).erase 0).Nonempty := by
    rw [← Finset.card_pos, card_erase_zero]; omega
  classical
  rw [uniformNonzero, dite_eq_left hne, PMF.uniformOfFinset_apply, card_erase_zero]
  by_cases ha : a = 0
  · simp [ha]
  · rw [ite_eq_left (by simp [ha]), ENNReal.toReal_inv, ENNReal.toReal_natCast, ite_eq_right ha,
      Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, one_div]

/-- **The noise of `asm:lpn`**: `0` with probability `1 - η`, each non-zero value `η/(r-1)`. -/
theorem lpnNoise_apply_toReal (r : ℕ) [NeZero r] (hr : 2 ≤ r) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (a : ZMod r) : (lpnNoise r η a).toReal = if a = 0 then 1 - η else η / ((r : ℝ) - 1) := by
  rw [lpnNoise, PMF.bind_apply, tsum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, PMF.coin_apply_toReal, PMF.coin_apply_toReal,
    uniformNonzero_apply_toReal r hr, rate_of_mem h0 h1, PMF.pure_apply]
  by_cases ha : a = 0 <;> simp [ha]
  ring

/-- **`𝒟_τ`** (`def:replacement-noise`): each value `τ/r`, plus `1 - τ` at `0`. -/
theorem replacementNoise_apply_toReal (r : ℕ) [NeZero r] {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (a : ZMod r) : (replacementNoise r τ a).toReal = (if a = 0 then 1 - τ else 0) + τ / r := by
  rw [replacementNoise, PMF.bind_apply, tsum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, PMF.coin_apply_toReal, PMF.coin_apply_toReal,
    uniformOfFintype_apply_toReal', ZMod.card, rate_of_mem h0 h1, PMF.pure_apply]
  by_cases ha : a = 0
  · simp [ha]; ring
  · simp [ha, div_eq_mul_inv]

/-- **The paper's identity**: for `r ≥ 2` and `0 ≤ η` with `τ = rη/(r-1) ≤ 1` (that is,
`η ≤ 1 - 1/r`), the noise of `asm:lpn` at rate `η` is `𝒟_τ`. The side condition keeps the replacement rate
in `[0, 1]`. -/
theorem lpnNoise_eq_replacementNoise (r : ℕ) [NeZero r] (hr : 2 ≤ r) {η : ℝ} (h0 : 0 ≤ η)
    (h1 : (r : ℝ) * η / ((r : ℝ) - 1) ≤ 1) :
    lpnNoise r η = replacementNoise r ((r : ℝ) * η / ((r : ℝ) - 1)) := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hτ0 : 0 ≤ (r : ℝ) * η / ((r : ℝ) - 1) := by positivity
  have hη1 : η ≤ 1 := by
    rw [div_le_one hr0] at h1; nlinarith
  ext a
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    lpnNoise_apply_toReal r hr h0 hη1, replacementNoise_apply_toReal r hτ0 h1]
  have hrne : (r : ℝ) ≠ 0 := by linarith
  have hr1ne : (r : ℝ) - 1 ≠ 0 := hr0.ne'
  by_cases ha : a = 0
  · simp [ha]; field_simp; ring
  · simp [ha]; field_simp

end LevelledHE.Lib.Assumptions

end
