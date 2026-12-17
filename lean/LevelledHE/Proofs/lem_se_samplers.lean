module

public import LevelledHE.Statements.lem_se_samplers
public import LevelledHE.Lib.SEParams.Setup

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Lib.SEParams

theorem lem_se_samplers : Statements.lem_se_samplers := by
  refine ⟨?_, ?_, range_sampler, ?_, ?_⟩
  · intro P t ht htP
    obtain ⟨hnone, hsome⟩ := modulusLaw_factorization P htP
    exact ⟨P.failure_le t htP, drawModulus_failure_le P htP,
      sub_pos.mpr (P.bound_lt_one t htP), hnone,
      fun pq h => drawModulus_support (by omega) h, hsome⟩
  · intro t N ht hN
    exact (Lib.Samplers.unit_sampler t N ht hN).2
  · intro ι β α sampler P m ε h
    exact Lib.Samplers.couple_cappedRun_exactRun h
  · intro P t ht htP
    refine ⟨setup_proximity P t ht htP (fun N o => o.map fun c => (N, c)) (fun _ _ => rfl), ?_⟩
    have hc := setup_proximity P t ht htP (fun N o => some (N, o.getD 1)) (fun _ _ => rfl)
    rw [SE.drawSetup, ProbComp.eval_map]
    convert hc using 2
    funext o
    cases o <;> rfl

end LevelledHE

end
