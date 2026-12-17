module

public import LevelledHE.Statements.lem_se_cycle_game
public import LevelledHE.Lib.SECycle.ClosedGame
public import LevelledHE.Proofs.lem_se_uniform_sampler
public import LevelledHE.Proofs.lem_se_samplers
public import LevelledHE.Proofs.lem_se_admissible

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Filter Lib.SECycle

set_option maxHeartbeats 700000 in
/-- The capped and exact laws differ by the setup and range-sampling errors of
`lem:se-cycle-game`, s11_closed.tex. The framing maps preserve the public view. -/
theorem lem_se_cycle_game : Statements.lem_se_cycle_game := by
  refine ⟨?_, keyCycleReformat_polyTime, keyCycleUnformat_polyTime, ?_⟩
  · intro P lam hp
    let p := SE.params lam
    have hclose := closedINDCPALaw_closeTo_exact lem_se_samplers lem_se_admissible P lam hp
    refine ⟨hclose, ?_, uniform_keyCycleSamplingError lem_se_uniform_sampler P lam hp.1, ?_,
      fixedWiring_reformat p.t p.J, fixedWiring_unformat p.t p.J⟩
    · intro A
      have h := wordAdvantage_abs_sub_le_closeTo (keyCycleSamplingError_nonneg P hp.2)
        (hclose false) (hclose true) A
      rw [wordAdvantage_map] at h
      exact h
    · intro b word hw
      have hl : word.length = SE.keyCycleViewWidth p.t p.J :=
        length_of_mem_keyCycleGameWith hp.1 hp.2 hw
      refine ⟨hl, keyCycleReformat_length (t := p.t) (J := p.J) hl, keyCycleUnformat_reformat (t := p.t) ?_⟩
      rw [hl, SE.keyCycleViewWidth]
      omega
  · intro P hc hP
    have hs := closedINDCPALaw_secure_iff lem_se_samplers lem_se_admissible P hc hP
    have ht : ∀ᶠ lam in Filter.atTop, SE.SetupTests lam :=
      (keyCycleDefined_eventually P hc).mono (fun _ hp => hp.1)
    exact ⟨hs, (closedScheme_indcpa_iff_closedINDCPALaw P ht).trans hs⟩

end LevelledHE

end
