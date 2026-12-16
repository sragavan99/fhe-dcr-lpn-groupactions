module

public import LevelledHE.Statements.lem_interval_failure
public import LevelledHE.Lib.IntervalFailure.Adaptive
public import LevelledHE.Lib.IntervalFailure.SingleRead
public import LevelledHE.Proofs.lem_hoeffding
public import LevelledHE.Proofs.lem_residue_poly

/-! Interval failures for fixed and adaptive lifted reads. -/

@[expose] public section

namespace LevelledHE

open Lib.IntervalFailure

theorem lem_interval_failure : Statements.lem_interval_failure := by
  intro π hπ key hk
  constructor
  · exact fixed_read_failure_le lem_hoeffding lem_residue_poly hπ hk
  · intro ι keys hkeys q S β hβ
    apply strategy_failure_le keys S β
    intro i r hr ω
    exact (fixed_read_failure_le lem_hoeffding lem_residue_poly hπ (hkeys i) r hr ω).trans (hβ r hr)

end LevelledHE

end
