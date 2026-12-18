module

public import LevelledHE.Statements.lem_se_sim_size
public import LevelledHE.Lib.SESecurity.Power
public import LevelledHE.Lib.SESecurity.CappedRange

@[expose] public section

namespace LevelledHE

open Lib.SESecurity SE

theorem lem_se_sim_size : Statements.lem_se_sim_size := by
  intro t ht
  let w := simWordWidth t
  have hw : 0 < w := by dsimp only [w, simWordWidth]; omega
  have htw : t ≤ w := by dsimp only [w, simWordWidth]; omega
  have hw₃ : 0 < w ^ 3 := by positivity
  have hw₂₃ : w ^ 2 ≤ w ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hw
  refine ⟨⟨rippleAdder w, wordSubtract w, wordCompare w, wordSelect w, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ⟨simPowMod t, ?_, simPowMod_eval t ht⟩, ⟨simCappedRange t, ?_, simCappedRange_eval t⟩⟩
  · rw [rippleAdder_size]; omega
  · rw [wordSubtract_size]; omega
  · rw [wordCompare_size]; omega
  · rw [wordSelect_size]; omega
  · intro x y hx hy
    exact ⟨rippleAdder_eval w x y hx hy, wordSubtract_eval w x y hx hy,
      wordCompare_eval w x y hx hy, fun b => by rw [wordSelect_eval]; cases b <;> rfl⟩
  · intro square
    refine ⟨simMulMod t square, ?_, simMulMod_eval t ht square⟩
    exact (simMulMod_size_le t ht square).trans (Nat.mul_le_mul_right _ (by decide))
  · exact (simPowMod_size_le t ht).trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) hw₃)
  · rw [simCappedRange_size]
    change w * (19 * (w + 1)) + t ^ 2 * (8 * w + 19 * (w + 1)) < 2 ^ 14 * w ^ 3
    have hMask := Nat.mul_le_mul_left w (show 19 * (w + 1) ≤ 38 * w by omega)
    have hDraw := Nat.mul_le_mul (Nat.pow_le_pow_left htw 2)
      (show 8 * w + 19 * (w + 1) ≤ 46 * w by omega)
    norm_num
    nlinarith only [hMask, hDraw, hw₂₃, hw₃]

end LevelledHE

end
