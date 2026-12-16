module

public import LevelledHE.Defs.Closed
public import CslibFrontier.Languages.Probabilistic.Notation

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Probability

/-- `lem:closed-lane`, paper-v2 p1_cycle.tex at f8b6d4a6. Fix a closed key and the selected
operands of one lane. These selections fix the lane
circuit. Its `4t` derived reads and all slot reads share the single budget of
`3 H K_* V` capped draws, each with exhaustion probability at most `2⁻ᵗ²`. Over the remaining
coins, failure to obtain a unit decoding to the Boolean circuit's output on the exponent
bits has probability less than `1/1024`. -/
def lem_closed_lane : Prop :=
  ∀ S : LevelledSetup, IsLaneCircuitGenerator S.nandGen S.identGen →
    ∀ lam : ℕ, S.Tests lam →
    ∀ key : TransitionKey (S.tp lam), key.IsClosed →
    ∀ (ty : NodeType) (selected : List (List ℕ)),
      selected.length = (match ty with | .nand => 2 | .ident => 1) →
      (∀ B ∈ selected, B.length = 33 ∧ ∀ c ∈ B, c < key.pub.N ^ 2) →
      let P := S.prm lam
      let N := key.pub.N
      let C := S.closedLaneCircuit lam N ty selected
      let x := List.ofFn (exponentBits (S.tp lam) N)
      let run := S.closedLaneWithSelections lam key.pub ty selected
      DrawsAtMost SamplerRequest.sampler ((2 : ENNReal) ^ (P.t ^ 2))⁻¹
        run (3 * P.H * P.Kstar * numVars (S.tp lam)) ∧
      Pr[ProbComp.eval (DrawComp.run run),
        {c | ¬ (IsUnit (c : ZMod (N ^ 2)) ∧
          decodedBit N c = (C.valuesAt x P.Gamma).getD 0 false)}] < 1 / 1024

end LevelledHE.Statements

end
