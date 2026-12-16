module

public import LevelledHE.Statements.lem_levelize
public import LevelledHE.Lib.Decoder.LevelizeTime

/-! Proof of `lem_levelize`. -/

@[expose] public section

namespace LevelledHE

theorem lem_levelize : Statements.lem_levelize := by
  refine ⟨Lib.Decoder.levelize, Lib.Decoder.levelize_polytime, ?_⟩
  intro D m hD C hC
  exact Lib.Decoder.levelize_spec C hD hC

end LevelledHE

end
