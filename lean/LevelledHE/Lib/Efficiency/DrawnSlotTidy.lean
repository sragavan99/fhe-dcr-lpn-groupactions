module

public import LevelledHE.Lib.Efficiency.DrawnSlotOutput
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineTime
import LevelledHE.Sanity.SlotCost
import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly
import Cslib.Foundations.Data.Polynomial.Monotone

/-! The lane evaluator uses the residue component of the given-coins slot machine. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Turing.MultiTapeTM LevelledHE.Lib.EfficiencyAlt

/-- The capped coin sampler and the coefficient-and-residue slot machine give a tidy residue
machine for the lane loop. -/
theorem drawn_slot_tidy_of_coefficients (S : LevelledSetup) {q : Polynomial ℕ}
    (hcoins : IsPPTOn encSlotDrawnInput encSlotInput (slotWithCoins S))
    (hgiven : DetTimedOn encSlotInput encSlotOutput S.slotComputationWithCoefficients
      S.SlotSupported (fun _ a => q.eval a.1)) :
    ∃ p : Polynomial ℕ, TidyTimedOn encSlotDrawnInput encNat S.slotDrawn S.SlotDrawnSupported
      (fun _ a => p.eval (encSlotDrawnInput a).length) := by
  obtain ⟨u, hdraw⟩ := TidyTimedOn.of_isPPTOn (U := S.SlotDrawnSupported)
    (size := fun _ a => (encSlotDrawnInput a).length) hcoins ⟨Polynomial.X, fun _ _ _ => by simp⟩
  obtain ⟨c, t, ht, ht'⟩ := TidyTimedOn.of_det hgiven
  have hdet : TidyTimedOn encSlotInput encSlotOutput (fun a => pure (S.slotComputationWithCoefficients a))
      S.SlotSupported (fun _ a => (Polynomial.C c * (q + 1)).eval (encSlotInput a).length) := by
    refine ⟨t, ht, fun i a ha => (ht' i a ha).trans ?_⟩
    have hlen : a.1 ≤ (encSlotInput a).length := by
      simp only [encSlotInput, length_encProd, encUnary_apply, List.length_replicate]
      omega
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Polynomial.eval_mono q hlen) _)
  obtain ⟨p, h⟩ := hdraw.bind_polynomial hdet (fun _ a ha b hb => by
    rw [slotWithCoins, ProbComp.eval_map] at hb
    obtain ⟨coins, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    exact Sanity.SlotCost.slotDrawn_outcome S a ha coins hc)
  obtain ⟨r, hproj⟩ := h.map_polytime (ComputableInPolyTime.snd (encList encRat) encNat)
  refine ⟨r, hproj.congr fun ⟨lam, d, g⟩ => ?_⟩
  rw [LevelledSetup.slotDrawn, drawRun_bind, slotWithCoins, bind_map_left, map_eq_bind_pure_comp]
  simp only [drawRun_pure, bind_assoc, pure_bind, Function.comp_def]
  rfl

end LevelledHE.Lib.Efficiency

end
