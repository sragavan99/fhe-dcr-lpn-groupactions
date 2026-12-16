module

public import LevelledHE.Statements.lem_primorial
public import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace LevelledHE

theorem lem_primorial : Statements.lem_primorial := by
  intro x hx
  change primorial x ≤ 4 ^ (x - 1)
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => omega
    | succ n =>
      rcases n.even_or_odd with ⟨m, rfl⟩ | hn
      · rcases m.eq_zero_or_pos with rfl | hm
        · simp
        · have h := ih (m + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at h
          calc
            primorial (m + m + 1) = primorial (m + 1 + m) := by rw [add_right_comm]
            _ ≤ primorial (m + 1) * Nat.choose (m + 1 + m) (m + 1) :=
              primorial_add_le m.le_succ
            _ = primorial (m + 1) * Nat.choose (2 * m + 1) m := by
              rw [Nat.choose_symm_add, two_mul, add_right_comm]
            _ ≤ 4 ^ m * 4 ^ m := Nat.mul_le_mul h (Nat.choose_middle_le_pow m)
            _ = 4 ^ (m + m + 1 - 1) := by rw [← pow_add, Nat.add_sub_cancel]
      · rcases eq_or_ne n 1 with rfl | hne
        · decide
        · rw [primorial_succ hne hn]
          exact (ih n (by omega) (by obtain ⟨k, hk⟩ := hn; omega)).trans
            (Nat.pow_le_pow_right (by decide) (by omega))

end LevelledHE

end
