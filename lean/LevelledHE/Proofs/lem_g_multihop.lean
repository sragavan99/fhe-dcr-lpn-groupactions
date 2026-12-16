module

public import LevelledHE.Statements.lem_g_multihop
public import LevelledHE.Proofs.lem_g_closed_good
public import LevelledHE.Proofs.lem_g_closed_correct
public import LevelledHE.Lib.GClosed.Adaptive

@[expose] public section

namespace LevelledHE

open G LevelledHE.Lib.GClosed Filter

theorem lem_g_multihop : Statements.lem_g_multihop := by
  intro F
  filter_upwards [lem_g_closed_good F, lem_g_closed_correct F] with lam hgood hcorrect
  dsimp only
  intro t strategy schedule
  constructor
  · exact closedMultiHop_project F (G.params lam) schedule strategy
  · intro hschedule _ hbounded
    constructor
    · refine closedMultiHop_bad_le F (G.params lam) schedule strategy t hgood.1 ?_ hschedule hbounded
      intro D C s
      dsimp only
      intro hs
      exact ((hcorrect D C s).2.2 schedule hs).2
    · intro _ result _ hresult
      exact closedMultiHop_decrypt_good (result := result) hresult

end LevelledHE
end
