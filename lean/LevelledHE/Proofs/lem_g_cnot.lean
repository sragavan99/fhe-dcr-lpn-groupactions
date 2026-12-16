module

public import LevelledHE.Statements.lem_g_cnot
public import LevelledHE.Lib.GTransition.Fusion

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Quantum P2 Lib.GTransition

theorem lem_g_cnot : Statements.lem_g_cnot := by
  intro ψ φ
  dsimp only
  rw [measure_fusion]
  constructor
  · rw [PMF.map_comp]
    exact PMF.map_id _
  · intro result h
    rcases (PMF.mem_support_map_iff _ _ _).mp h with ⟨bit, _, rfl⟩
    exact fusion_post_hasPhase (ψ + fusionSign bit φ) bit

end LevelledHE

end
