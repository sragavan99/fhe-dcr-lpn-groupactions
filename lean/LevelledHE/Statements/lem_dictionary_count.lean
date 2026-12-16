module

public import LevelledHE.Defs.Transition

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE

/-- `lem:dictionary-count` (paper-v2 p1_read.tex at f8b6d4a6).
For each field, choose at most `g_r` distinct mask coordinates and one nonzero symbol at every
chosen coordinate. The choices for different fields are independent, so their counts multiply.
This is combinatorial in the indicator ranges, so `lem:admissible` can use the formula before
admissibility has been established. -/
def lem_dictionary_count : Prop :=
  ∀ π : TransitionParams,
    numMonomials π = ∏ r ∈ π.R, ∑ j ∈ Finset.range (π.g r + 1),
      (π.d r).choose j * (r - 1) ^ j

end LevelledHE.Statements

end
