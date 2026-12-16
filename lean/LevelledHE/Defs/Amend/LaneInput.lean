module

public import LevelledHE.Defs.LevelledMachines

/-! The local key data that one invocation of Lane reads. -/

@[expose] public section

namespace LevelledHE.EvalKey

/-- Extract one layer's source boundary modulus, encrypted key bits and transition keys.
Present the layer at index zero for the frozen `LevelledSetup.lane`. -/
def laneLayer (ek : EvalKey) (i : ℕ) : EvalKey :=
  { boundary := [ek.boundary.getD i 0]
    inner := []
    keyBits := [ek.keyBits.getD i []]
    transitions := [ek.transitions.getD i []] }

end LevelledHE.EvalKey

end
