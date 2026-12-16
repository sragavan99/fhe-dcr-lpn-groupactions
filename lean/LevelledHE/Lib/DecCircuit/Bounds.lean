module

public import LevelledHE.Defs.AppCircuit

/-! Gate and depth bounds for the decoder, majority and levelling composition. -/

@[expose] public section

namespace LevelledHE.Lib.DecCircuit

/-- The decoder depth plus two parallel majorities and their final NAND fits below level `Γ`. -/
theorem lane_depth_bound {t : ℕ} (ht : 64 ≤ t) :
    8 * Nat.clog 2 (64 * (t + 1)) ^ 3 + 85 ≤ paramΓ t - 1 := by
  let a := Nat.clog 2 (64 * (t + 1))
  have ha : 13 ≤ a := by
    apply Nat.succ_le_of_lt
    exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (by omega)
  have ha3 : 13 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left ha 3
  change 8 * a ^ 3 + 85 ≤ 9 * a ^ 3 + 1 - 1
  omega

/-- At every admissible width there are at least two levelling stages. -/
theorem two_le_paramΓ {t : ℕ} (ht : 64 ≤ t) : 2 ≤ paramΓ t := by
  have h := lane_depth_bound ht
  omega

/-- The sum of at most 66 decoder sizes, two fixed majorities and a NAND gate. -/
theorem lane_gadget_size_bound {t : ℕ} (ht : 64 ≤ t) :
    66 * (17 * t * paramΛ t ^ 3) + 2 * 5544 + 1 ≤ 1200 * t * paramΛ t ^ 3 := by
  have hΛ : 2 ≤ paramΛ t := by
    have ht2 : 1 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega : 1 ≤ t) 2
    unfold paramΛ
    omega
  have hj : 512 ≤ t * paramΛ t ^ 3 :=
    Nat.mul_le_mul ht (Nat.pow_le_pow_left hΛ 3)
  calc
    66 * (17 * t * paramΛ t ^ 3) + 2 * 5544 + 1 =
        1122 * (t * paramΛ t ^ 3) + 11089 := by ring
    _ ≤ 1200 * (t * paramΛ t ^ 3) := by omega
    _ = 1200 * t * paramΛ t ^ 3 := by ring

/-- The levelling bound for a lane gadget is at most `H`. -/
theorem lane_level_size_bound {t : ℕ} (ht : 64 ≤ t) :
    (1200 * t * paramΛ t ^ 3 + 4 * t + 2) * paramΓ t ≤ paramH t := by
  have hΛ : 2 ≤ paramΛ t := by
    have ht2 : 1 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega : 1 ≤ t) 2
    unfold paramΛ
    omega
  have hcube : 8 ≤ paramΛ t ^ 3 := Nat.pow_le_pow_left hΛ 3
  have hscaled : 8 * t ≤ t * paramΛ t ^ 3 := by
    simpa only [Nat.mul_comm t 8] using Nat.mul_le_mul_left t hcube
  calc
    _ ≤ (1200 * t * paramΛ t ^ 3 + t * paramΛ t ^ 3) * paramΓ t :=
      Nat.mul_le_mul_right _ (by omega)
    _ = paramH t := by unfold paramH; ring

end LevelledHE.Lib.DecCircuit

end
