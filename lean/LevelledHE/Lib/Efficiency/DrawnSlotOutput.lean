module

public import LevelledHE.Lib.Efficiency.DrawnComposition
import LevelledHE.Sanity.SlotCost

/-! Use the same capped coins for the slot coefficients and the output residue. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Turing.MultiTapeTM

theorem timedOn_slotDrawnWithCoefficients_of_given (S : LevelledSetup) (p q : Polynomial ℕ)
    (hdraw : TimedOn encSlotDrawnInput encSlotInput (slotWithCoins S)
      S.SlotDrawnSupported (fun _ a => p.eval a.1))
    (hgiven : DetTimedOn encSlotInput encSlotOutput S.slotComputationWithCoefficients S.SlotSupported
      (fun _ a => q.eval a.1)) :
    TimedOn encSlotDrawnInput encSlotOutput S.slotDrawnWithCoefficients S.SlotDrawnSupported
      (fun _ a => (2 * p + q + 4).eval a.1) := by
  have h := timedOn_bind_det (r := fun _ a => q.eval a.1) hdraw hgiven (by
    intro _ a ha b hb
    rw [slotWithCoins, ProbComp.eval_map] at hb
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    exact ⟨Sanity.SlotCost.slotDrawn_outcome S a ha c hc, le_rfl⟩)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  exact timedOn_congr h fun ⟨lam, d, gate⟩ => by
    rw [LevelledSetup.slotDrawnWithCoefficients, drawRun_bind, slotWithCoins, bind_map_left]
    simp only [drawRun_pure]

end LevelledHE.Lib.Efficiency

end
