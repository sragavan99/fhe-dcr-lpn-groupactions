module

public import LevelledHE.Statements.lem_se_chain
public import LevelledHE.Lib.SESecurity.ChainLaw
import LevelledHE.Proofs.lem_se_admissible
import LevelledHE.Proofs.lem_se_samplers

@[expose] public section

namespace LevelledHE

open Cslib SE Lib.SESecurity

theorem lem_se_chain : Statements.lem_se_chain := by
  intro P lam L b h
  exact ⟨length_chainPositions _ _,
    fun _ hs => keyIndex_lt_of_mem_chainPositions (by simp [SE.SchemeParams.M]) hs,
    table_mem_chainPositions _ _, capped_view_eq_chain lem_se_admissible P lam L b h,
    exact_view_eq_chain lem_se_samplers lem_se_admissible P lam L b h⟩

end LevelledHE

end
