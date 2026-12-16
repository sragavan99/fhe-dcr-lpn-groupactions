module

public import LevelledHE.Statements.lem_chain
public import LevelledHE.Lib.Chain.ViewLaws

/-! Proof of `lem_chain` by reordering independent draws in both laws. -/

@[expose] public section

namespace LevelledHE

theorem lem_chain : Statements.lem_chain := by
  intro S lam L b
  exact ⟨Lib.Chain.eval_run_view_eq_chainView S lam L b,
    Lib.Chain.exactEval_view_eq_chainView S lam L b⟩

end LevelledHE

end
