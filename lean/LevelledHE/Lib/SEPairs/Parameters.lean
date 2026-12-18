module

public import LevelledHE.Defs.SE.Params

@[expose] public section

namespace LevelledHE.Lib.SEPairs

theorem lam_pos_of_tests {lam : ℕ} (tests : SE.SetupTests lam) : 1 ≤ lam := by
  by_contra! h
  obtain rfl : lam = 0 := by omega
  have ht := tests.t_ge
  change 64 ≤ Nat.clog 2 (0 + 2) ^ 4 at ht
  exact (by decide +kernel : ¬ 64 ≤ Nat.clog 2 (0 + 2) ^ 4) ht

theorem keyModulus_pos {π : SE.TransitionParams} {N : ℕ} (hN : SE.IsKeyModulus π N) :
    0 < N :=
  (Nat.pow_pos (by decide : 0 < 2)).trans_le hN.2.1

theorem keyModulus_sq_lt {π : SE.TransitionParams} {N : ℕ} (hN : SE.IsKeyModulus π N) :
    N ^ 2 < 2 ^ (4 * π.t) := by
  simpa only [← pow_mul, show 2 * π.t * 2 = 4 * π.t by omega] using
    Nat.pow_lt_pow_left hN.2.2.1 (by decide : 2 ≠ 0)

end LevelledHE.Lib.SEPairs

end
