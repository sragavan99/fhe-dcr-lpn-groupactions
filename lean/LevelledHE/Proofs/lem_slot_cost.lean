module

public import LevelledHE.Statements.lem_slot_cost
public import LevelledHE.Lib.Efficiency.CoinMachines
public import LevelledHE.Lib.Efficiency.DrawnSlotOutput
public import LevelledHE.Lib.Efficiency.DictionaryMachine
public import LevelledHE.Lib.DecPolyMachineAlt.Coefficients
public import LevelledHE.Lib.ReadMachineAlt.Timing
public import LevelledHE.Lib.TransitionAlt.SlotMachine
public import LevelledHE.Lib.EfficiencyAlt.P1ParamTable
import LevelledHE.Proofs.lem_admissible

/-! The capped draws prepare the same input as the given-coins computations. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Turing.MultiTapeTM Lib.Efficiency Lib.EfficiencyAlt

theorem lem_slot_cost : Statements.lem_slot_cost := by
  intro α θ δ' htemplate
  obtain ⟨εD, δ, εL, htemplate⟩ := htemplate
  let S : LevelledSetup := ⟨α, θ, δ', fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩
  have hθ : 0 ≤ S.theta := zero_le_one.trans htemplate.one_le_theta
  have hα := hθ.trans htemplate.theta_le_alpha
  have hδ := htemplate.delta'_pos.le
  have hparam := paramTable_polyTime S hθ hα hδ
  have htable := paramTable_at_lambda S hparam
  obtain ⟨pr, hr⟩ := Lib.ReadMachineAlt.slot_cost_read_timed lem_admissible S htemplate htable
  obtain ⟨pd, hd⟩ := Lib.DecPolyMachineAlt.detTimedOn_decPolyComputation lem_admissible S hθ hα hδ
    htable (enumerateDictionary S) (polyTime_enumerateDictionary S hθ htable) (enumerateDictionary_eq S)
  obtain ⟨pdict, hdict⟩ := detTimedOn_dictionaryRows S hθ htable lem_admissible
  obtain ⟨ps, hs⟩ := Lib.TransitionAlt.detTimedOn_slotComputationWithCoefficients S pdict pd hdict hd
    (Lib.TransitionAlt.exists_polynomial_encSlotInput_length S hθ htable lem_admissible)
  obtain ⟨qr, hqr⟩ := timedOn_readWithCoins S hθ htable lem_admissible
  obtain ⟨qd, hqd⟩ := timedOn_decPolyWithCoins S hθ htable lem_admissible
  obtain ⟨qs, hqs⟩ := timedOn_slotWithCoins S hθ htable lem_admissible
  have hr' := timedOn_readDrawn_of_given S qr pr hqr hr
  have hd' := timedOn_decPolyDrawn_of_given S qd pd hqd hd
  have hs' := timedOn_slotDrawnWithCoefficients_of_given S qs ps hqs hs
  let p := pr + pd + ps + (2 * qr + pr + 4) + (2 * qd + pd + 4) + (2 * qs + ps + 4)
  have hp (n : ℕ) : pr.eval n ≤ p.eval n ∧ pd.eval n ≤ p.eval n ∧ ps.eval n ≤ p.eval n ∧
      (2 * qr + pr + 4).eval n ≤ p.eval n ∧ (2 * qd + pd + 4).eval n ≤ p.eval n ∧
      (2 * qs + ps + 4).eval n ≤ p.eval n := by
    simp only [p, Polynomial.eval_add]
    omega
  refine ⟨p, fun _ _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact detTimedOn_mono hr (fun _ a => (hp a.1).1)
  · exact detTimedOn_mono hd (fun _ a => (hp a.1).2.1)
  · exact detTimedOn_mono hs (fun _ a => (hp a.1).2.2.1)
  · exact timedOn_mono hr' (fun _ a => (hp a.1).2.2.2.1)
  · exact timedOn_mono hd' (fun _ a => (hp a.1).2.2.2.2.1)
  · exact timedOn_mono hs' (fun _ a => (hp a.1).2.2.2.2.2)

end LevelledHE

end
