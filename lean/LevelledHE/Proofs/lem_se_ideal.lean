module

public import LevelledHE.Statements.lem_se_ideal
public import LevelledHE.Lib.SESecurity.Ideal
import LevelledHE.Proofs.lem_se_chain
import LevelledHE.Proofs.lem_se_samplers

@[expose] public section

namespace LevelledHE

open Lib.SESecurity

theorem lem_se_ideal : Statements.lem_se_ideal := by
  intro P lam L ht
  dsimp only
  intro htP
  exact ⟨levelledHybridLaw_zero P lam L ht htP, fun b =>
    ⟨exact_levelledView_map_eq_ideal lem_se_chain lem_se_samplers P lam L b ht htP,
      closeTo_levelledViewLaw_ideal lem_se_chain lem_se_samplers P lam L b ht htP⟩⟩

end LevelledHE

end
