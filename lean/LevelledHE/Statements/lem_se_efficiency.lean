module

public import LevelledHE.Defs.SE.LevelledMachines

@[expose] public section

namespace LevelledHE.Statements

/-- `lem:se-efficiency`, short-exponent write-up s9_levelled.tex at a7d4e8d8.
The common algorithm and parameter polynomial depends on the sampler only through its
certified running-time polynomial. D5, L14′, L17 and L32 give machine clocks in the stated
quantities, including Eval on missing operand words, and an Eval prefix law on every input list. -/
def lem_se_efficiency : Prop :=
  ∀ samplerClock : Polynomial ℕ, ∃ p : Polynomial ℕ,
    ∀ P : SE.PrimeSampler, P.clock = samplerClock → SE.LevelledEfficiencyBounds P p

end LevelledHE.Statements

end
