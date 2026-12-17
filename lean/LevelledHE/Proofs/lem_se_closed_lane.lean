module

public import LevelledHE.Statements.lem_se_closed_lane
import LevelledHE.Lib.SEClosed.Selection
import LevelledHE.Proofs.lem_se_one_lane
import LevelledHE.Lib.Samplers.Retry

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Lib.SEClosed

set_option maxHeartbeats 800000 in
/-- Specialize the levelled transition and circuit analyses to the closed self-transition. -/
theorem lem_se_closed_lane : Statements.lem_se_closed_lane := by
  intro lam htests p key hkey ty selected harity hselected
  let C := SE.laneCircuit p.t p.ell key.transition.pub.N ty selected
  have htransition := hkey.2.2.2.2.2.2
  obtain ⟨hl, hi, hs, hw, hz, _⟩ :=
    laneCircuit_spec htests htransition.modulus ty selected harity hselected
  have hl' : C.levels = p.Gamma := hl
  have hwidth : C.width p.Gamma = 1 := by
    rw [← hl']
    exact hz
  have hrun := lem_se_one_lane lam htests key.publicData.N hkey.1
    (fun _ => key.x) (fun _ _ => htransition.src_lt)
    (fun _ => key.transition) (fun _ _ => ⟨htransition, rfl, rfl, rfl⟩)
    C hw hl hi hwidth hs
  refine ⟨?_, hrun.2⟩
  intro c hc
  change c ∈ (ProbComp.eval (SE.laneRun p.toTransitionParams p.Gamma
    (fun _ => key.transition.pub) C (SE.derivedInputs key.transition.pub)).run).support at hc
  simp only [SE.DrawComp.run, Lib.Samplers.eval_cappedRun, SE.laneRun,
    OracleComp.evalWith_bind, OracleComp.evalWith_pure] at hc
  rw [PMF.mem_support_bind_iff] at hc
  obtain ⟨coins, _, hc⟩ := hc
  rw [PMF.mem_support_pure_iff] at hc
  subst c
  exact hrun.1 coins

end LevelledHE

end
