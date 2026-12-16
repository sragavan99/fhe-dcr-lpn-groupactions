module

public import LevelledHE.Statements.lem_adder
public import LevelledHE.Lib.Arith.AdderTime

/-! Proof of the carry-lookahead adder and the induced threshold comparison. -/

@[expose] public section

namespace LevelledHE

open LevelledHE.Lib.Arith

theorem lem_adder : Statements.lem_adder :=
  ⟨⟨adder, adder_polytime, fun u _ =>
      ⟨adder_size_le u, adder_depth_le u, adder_eval u⟩⟩,
    comparator, comparator_polytime, fun u threshold _ hpos hle =>
      ⟨comparator_size_le (u, threshold), comparator_depth_le (u, threshold),
        fun a ha => comparator_eval u threshold a hpos hle ha⟩⟩

end LevelledHE

end
