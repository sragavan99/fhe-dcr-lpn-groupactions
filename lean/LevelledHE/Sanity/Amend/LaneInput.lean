module

public import LevelledHE.Defs.Amend.LaneInput

/-! Exercise the extraction of a later layer from a multi-layer evaluation key. -/

@[expose] public section

namespace LevelledHE.Sanity.Amend

private def laneKey : EvalKey :=
  ⟨[15, 35, 77], [[21], [55]], [[1, 2], [3, 4]],
    [[⟨15, 35, [], [], []⟩], [⟨35, 77, [], [], []⟩]]⟩

example : laneKey.laneLayer 1 = ⟨[35], [], [[3, 4]], [[⟨35, 77, [], [], []⟩]]⟩ := rfl

-- The second layer's encrypted key bits differ from those of the first layer.
example : (laneKey.laneLayer 1).keyBits ≠ [[1, 2]] := by decide

end LevelledHE.Sanity.Amend

end
