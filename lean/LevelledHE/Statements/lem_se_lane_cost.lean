module

public import LevelledHE.Defs.SE.LevelledMachines

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability
open LevelledHE.SE

/-- `lem:se-lane-cost`, short-exponent write-up s9_levelled.tex at a7d4e8d8.
Lane uses only the table block for the selected layer. On every ordinary evaluation key,
a machine runs this local program within one polynomial in `λ` and the encoded operand
length, as in the D5 and L14′ clock for Part I's lane. The operand length accounts for the
tape traversal replacing the write-up's random-access operand selection. The same clock
also covers the repeated self-transition and mixed lane counts used by Closed Eval. -/
def lem_se_lane_cost : Prop :=
  ∃ p : Polynomial ℕ,
    TimedOn encSELaneInput encSEPair laneComputation
      (fun L => LaneSupported L ∪ LaneInvocationSupported)
      (fun _ a => p.eval (a.lam + (encPairLists a.operands).length)) ∧
    ∀ lam key i (nand : Bool) operands,
      ProbComp.eval (laneComputation ⟨lam, key.N, key.layerTables (SE.params lam) i, nand, operands⟩) =
      ProbComp.eval (SE.DrawComp.run
        (SE.lane (SE.params lam) key i (if nand then .nand else .ident) operands))

end LevelledHE.Statements

end
