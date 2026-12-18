module

public import LevelledHE.Defs.SE.Params
public import LevelledHE.Defs.SE.Assumptions
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

@[expose] public section

namespace LevelledHE.Lib.SEParams

/-- The integer ceiling square root lies above the real root and within one of it.
The argument follows the square-root estimate in `LevelledHE.Lib.GSetup.ParamScale`. -/
theorem ceilSqrt_bounds (n : ℕ) :
    Real.sqrt n ≤ (G.ceilSqrt n : ℝ) ∧ (G.ceilSqrt n : ℝ) ≤ Real.sqrt n + 1 := by
  have hs := Real.nat_sqrt_le_real_sqrt (a := n)
  have hs' := Real.real_sqrt_le_nat_sqrt_succ (a := n)
  simp only [G.ceilSqrt]
  split
  · push_cast
    exact ⟨hs', by linarith only [hs]⟩
  · rename_i h
    have he : n.sqrt ^ 2 = n := by
      rw [pow_two]
      exact le_antisymm (Nat.sqrt_le n) (not_lt.mp h)
    have he' : Real.sqrt n = (n.sqrt : ℝ) := by
      conv_lhs => rw [← he, Nat.cast_pow, Real.sqrt_sq (by positivity)]
    rw [he']
    exact ⟨le_rfl, by linarith⟩

/-- The real scale associated with the canonical length `ell`. -/
theorem ell_real_bounds (v : ℕ) :
    (v : ℝ) ^ (3 / 2 : ℝ) ≤ (SE.paramsAtV v).ell ∧
    ((SE.paramsAtV v).ell : ℝ) ≤ (v : ℝ) ^ (3 / 2 : ℝ) + 1 := by
  have h := ceilSqrt_bounds (v ^ 3)
  rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ v)] at h
  norm_num at h
  exact h

/-- The floor cube root of the square of the canonical exponent length is the scale. -/
theorem ell_square_bounds (v : ℕ) (hv : 1 ≤ v) :
    v ^ 3 ≤ (SE.paramsAtV v).ell ^ 2 ∧ (SE.paramsAtV v).ell ^ 2 < (v + 1) ^ 3 := by
  change v ^ 3 ≤ G.ceilSqrt (v ^ 3) ^ 2 ∧
    G.ceilSqrt (v ^ 3) ^ 2 < (v + 1) ^ 3
  let s := Nat.sqrt (v ^ 3)
  have hs : s * s ≤ v ^ 3 := Nat.sqrt_le _
  have hs' : v ^ 3 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hle : s ≤ v ^ 2 := by
    have h : v ^ 3 ≤ (v ^ 2) ^ 2 := by
      nlinarith [Nat.mul_le_mul_left (v ^ 3) hv]
    exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (h.trans_lt
      (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))))
  have hgap : (s + 1) ^ 2 < (v + 1) ^ 3 := by
    nlinarith [Nat.mul_pos (show 0 < v by omega) (show 0 < v by omega)]
  change v ^ 3 ≤ (if s * s < v ^ 3 then s + 1 else s) ^ 2 ∧
    (if s * s < v ^ 3 then s + 1 else s) ^ 2 < (v + 1) ^ 3
  split
  · exact ⟨by simpa only [pow_two] using hs'.le, hgap⟩
  · rename_i h
    refine ⟨by simpa only [pow_two] using not_lt.mp h, ?_⟩
    exact (Nat.pow_le_pow_left (Nat.le_succ s) 2).trans_lt hgap

end LevelledHE.Lib.SEParams

end
