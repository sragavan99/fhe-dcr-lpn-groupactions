module

public import LevelledHE.Defs.Cycle
import LevelledHE.Sanity.Levelled
public import CslibFrontier.Tactic.PolyTime

/-! The two word maps between the exact game and the closed IND-CPA view. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Turing.MultiTapeTM

theorem cycleReformat_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => keyCycleReformat a.1 a.2)
      (encProd encUnary encBits) encBits := by
  unfold keyCycleReformat
  polytime

theorem cycleUnformat_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => keyCycleUnformat a.1 a.2)
      (encProd encUnary encBits) encBits := by
  unfold keyCycleUnformat
  polytime

theorem cycleUnformat_reformat {t : ℕ} {w : List Bool} (h : 4 * t ≤ w.length) :
    keyCycleUnformat t (keyCycleReformat t w) = w := by
  let k := 4 * t
  change k ≤ w.length at h
  have hk : (w.take k).length = k := by simp [min_eq_left h]
  unfold keyCycleUnformat keyCycleReformat
  change (w.take k ++ w).take k ++ (w.take k ++ w).drop (2 * k) = w
  rw [List.take_left' hk, List.drop_append, List.drop_eq_nil_of_le (by omega),
    List.nil_append, show 2 * k - (w.take k).length = k by omega]
  exact List.take_append_drop k w

theorem cycle_game_word_length {α θ δ' : ℚ} {lam : ℕ}
    (h : SetupTests α θ δ' lam) {b : Bool} {w : List Bool}
    (hw : w ∈ (keyCycleGame α θ δ' lam b).support) :
    4 * (params α θ δ' lam).t ≤ w.length := by
  classical
  simp only [keyCycleGame, ite_eq_left h, PMF.support_map, Set.mem_image] at hw
  obtain ⟨view, _, rfl⟩ := hw
  simp only [encKeyCycleView, encClosedTransitionData, List.length_append, Sanity.Levelled.length_writeBits, SchemeParams.toTransitionParams]
  omega

theorem cycleReformat_word_length {t : ℕ} {w : List Bool} (h : 4 * t ≤ w.length) :
    (keyCycleReformat t w).length = w.length + 4 * t := by
  simp [keyCycleReformat, min_eq_left h, Nat.add_comm]

end LevelledHE.Lib.FHE

end
