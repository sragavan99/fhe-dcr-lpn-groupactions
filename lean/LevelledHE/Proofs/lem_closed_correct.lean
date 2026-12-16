module

public import LevelledHE.Statements.lem_closed_correct
public import LevelledHE.Proofs.lem_closed_lane
public import LevelledHE.Lib.Closed.EvalBounds
public import LevelledHE.Lib.Closed.EvalTails

/-! The capped closed evaluation has the claimed first-bad-gate failure bound. -/

@[expose] public section

namespace LevelledHE

theorem lem_closed_correct : Statements.lem_closed_correct := by
  intro S hgen lam ht key hk ℓ C μ inputs
  dsimp only
  intro hi
  exact ⟨Lib.Closed.closedEvalBundles_failure_le lem_closed_lane S hgen lam ht key hk C μ inputs hi,
    Lib.Closed.closedEvalBound_le_closedError S lam (closedGateCount C)⟩

end LevelledHE

end
