module

public import LevelledHE.Defs.SE.Closed
public import CslibFrontier.Languages.Probabilistic.Notation

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability

/-- `lem:se-closed-lane`, short-exponent write-up s11_closed.tex at a7d4e8d8.
For fixed selections the closed lane always outputs a unit pair valid under the closing exponent.
Its decoded bit differs from the decoder circuit's bit with probability less than `1/2048`. -/
def lem_se_closed_lane : Prop :=
  ∀ lam, SE.SetupTests lam →
    let p := SE.params lam
    ∀ key : SE.ClosedKey p.toTransitionParams, key.Valid →
    ∀ (ty : NodeType) (selected : List (List SE.Pair)),
      selected.length = (match ty with | .nand => 2 | .ident => 1) →
      (∀ B ∈ selected, B.length = 33 ∧ ∀ c ∈ B, SE.PairInRange key.publicData.N c) →
      let pub := key.transition.pub
      let C := SE.laneCircuit p.t p.ell pub.N ty selected
      let inputs := SE.derivedInputs pub
      let bits := List.ofFn (SE.truePoint (ell := p.ell) key.x)
      let law := ProbComp.eval (SE.closedLaneWithSelections p pub inputs ty selected).run
      (∀ c ∈ law.support, SE.ValidLane pub.N key.x c) ∧
      Pr[law, {c | SE.bitX pub.N key.x c ≠ (C.valuesAt bits p.Gamma).getD 0 false}] < 1 / 2048

end LevelledHE.Statements

end
