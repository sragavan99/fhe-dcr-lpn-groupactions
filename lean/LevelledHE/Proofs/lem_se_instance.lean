module

public import LevelledHE.Statements.lem_se_instance
public import LevelledHE.Lib.SEParams.Scale

@[expose] public section

namespace LevelledHE

open SE Lib.SEParams

theorem lem_se_instance : Statements.lem_se_instance := by
  intro v hv
  let ell := (paramsAtV v).ell
  have ⟨hlo, hhi⟩ := ell_square_bounds v (by omega)
  have hroot := Nat.nthRoot_eq_of_le_of_lt hlo hhi
  have ht : 3 ≤ v ^ 4 := (by decide : 3 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hv 4)
  have hreal : (v : ℝ) ^ (3 / 2 : ℝ) ≤ ell := (ell_real_bounds v).1
  refine ⟨hlo, hhi, hroot, ?_, rfl, ?_, ?_⟩
  · change max 3 (Nat.nthRoot 3 (ell ^ 2) ^ 4) = v ^ 4
    rw [hroot, max_eq_right ht]
  · intro ε hε
    change (v : ℝ) ^ (3 * ε / 2) ≤ (ell : ℝ) ^ ε
    rw [show 3 * ε / 2 = (3 / 2) * ε by ring, Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hreal hε.le
  · intro ell₀ h₀
    have h : (ell₀ : ℝ) ^ (2 / 3 : ℝ) ≤ v :=
      Nat.ceil_le.mp h₀
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
      Real.rpow_one] at h'
    exact_mod_cast h'.trans hreal

end LevelledHE

end
