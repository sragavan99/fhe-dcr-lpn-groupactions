module

public import LevelledHE.Defs.LaneVotes
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.List.Chain

@[expose] public section

namespace LevelledHE.Statements

open Cslib.Circuits Cslib.Probability LevelledHE.LaneVotes
open scoped BigOperators

open Classical in
/-- `lem:lane-votes-generic`, paper-v2 prelims.tex at f8b6d4a6. The input and constant bundles
are fixed and good for their values. A run records the fixed number of lanes at each gate and
all data computed along the way. The jointly distributed record of finitely many finite random
choices is represented by the finite support of `law`. The gate symbols lie in `Type`, which
admits an encoding of the symbols used by any finite program.

At every history of positive probability with good operands, each lane is correct with
probability at least `1 - p`. The joint law of the correctness indicators is the product of
their marginal laws. Then (a) the conditional probabilities of a bad bundle and of at most half
the lanes being correct have the stated exponential bounds, (b) the probability of a bad bundle
anywhere in an output cone is at most the sum of its gates' bad-bundle bounds, and (c) a cone
with fan-in at most two and paths of at most `L` gates has at most `2^L - 1` gates. -/
def lem_lane_votes_generic : Prop :=
  ∀ (Lane Record : Type) (correct : Lane → Bool → Prop),
  ∀ a : ℝ, 1 / 2 < a → a < 1 →
  ∀ (inputs gates : ℕ) (σ : Signature.{0}) (C : Program σ inputs gates)
    (I : Interpretation σ Bool) (μ : Fin inputs → Bool) (initial : Fin inputs → List Lane),
    (∀ i, IsGood a correct (μ i) (initial i)) →
  ∀ laneCount : Fin gates → ℕ, (∀ u, 0 < laneCount u) →
  ∀ law : PMF (Trace laneCount Lane Record), law.support.Finite →
    let value := C.trace I μ
    let goodOperands := fun (u : Fin gates) (trace : Trace laneCount Lane Record) =>
      ∀ i,
        let w := (C.lines u).wires i
        IsGood a correct (value w) (trace.bundle initial w)
    let goodAt := fun (u : Fin gates) (trace : Trace laneCount Lane Record) =>
      IsGood a correct (value (.gate u)) (trace.bundle initial (.gate u))
    ∀ p : ℝ, 0 ≤ p → p < 1 - a →
      (∀ (u : Fin gates) (trace : law.support), goodOperands u trace.val →
        let conditional := Trace.conditionBefore law u trace
        let indicators := conditional.map fun run (i : Fin (laneCount u)) =>
          decide (correct ((run.stages u).2 i) (value (.gate u)))
        indicators = PMF.pi (fun i => indicators.map fun bits => bits i) ∧
          ∀ i : Fin (laneCount u),
            1 - p ≤ Pr[conditional, {run | correct ((run.stages u).2 i) (value (.gate u))}]) →
      let badBound := fun u => Real.exp (-2 * (laneCount u : ℝ) * (1 - a - p) ^ 2)
      -- (a) Both conditional tail bounds at a gate with good operands.
      (∀ (u : Fin gates) (trace : law.support), goodOperands u trace.val →
        let conditional := Trace.conditionBefore law u trace
        Pr[conditional, {run | ¬ goodAt u run}] ≤ badBound u ∧
          Pr[conditional, {run | 2 * correctCount correct (value (.gate u))
            (run.bundle initial (.gate u)) ≤ laneCount u}] ≤
            Real.exp (-2 * (laneCount u : ℝ) * (1 / 2 - p) ^ 2)) ∧
      -- (b) A bad gate anywhere in the output cone.
      (∀ out : Fin gates,
        Pr[law, {run | ∃ u ∈ outputCone C out, ¬ goodAt u run}] ≤
          ∑ u ∈ outputCone C out, badBound u) ∧
      -- (c) Count the gates in a binary cone with paths of bounded length.
      (∀ (out : Fin gates) (L : ℕ), C.FanInAtMost 2 →
        (∀ path : List (Fin gates), path.IsChain (IsGateOperand C) →
          path.getLast? = some out → path.length ≤ L) →
        (outputCone C out).card ≤ 2 ^ L - 1)

end LevelledHE.Statements

end
