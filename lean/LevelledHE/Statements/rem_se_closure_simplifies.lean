module

public import LevelledHE.Defs.SE.Closed

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability

/-- `rem:se-closure-simplifies`, short-exponent write-up s11_closed.tex at a7d4e8d8.
The singleton inputs are exact powers under the closing exponent. For fixed operands their
shared values leave the lane law a product. A fixed-selection run uses the levelled read budget. -/
def rem_se_closure_simplifies : Prop :=
  ∀ lam, SE.SetupTests lam →
    let p := SE.params lam
    ∀ key : SE.ClosedKey p.toTransitionParams, key.Valid →
      let pub := key.transition.pub
      let inputs := SE.derivedInputs pub
      (∀ i : Fin p.ell,
        SE.IsPairPlaintext pub.N key.x (SE.derivedBit pub i)
          (pub.N / 2 * (SE.truePoint key.x i).toNat)) ∧
      (∀ (ty : NodeType) (operands : List (List SE.Pair)) (count : ℕ),
        let lane := ProbComp.eval (SE.closedLane p pub inputs ty operands).run
        ProbComp.eval (SE.closedGateBundle p pub inputs ty operands count).run =
          (List.range count).mapM (fun _ => lane)) ∧
      ∀ (ty : NodeType) (selected : List (List SE.Pair)),
        selected.length = (match ty with | .nand => 2 | .ident => 1) →
        (∀ B ∈ selected, B.length = 33 ∧ ∀ c ∈ B, SE.PairInRange pub.N c) →
        DrawsAtMost SE.SamplerRequest.sampler (((2 : ENNReal) ^ (p.t ^ 2))⁻¹)
          (SE.closedLaneWithSelections p pub inputs ty selected)
          (2 * p.H * p.Plist.length * p.Rlist.length * p.ell)

end LevelledHE.Statements

end
