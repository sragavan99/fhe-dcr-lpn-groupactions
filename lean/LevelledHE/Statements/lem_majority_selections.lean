module

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Languages.Probabilistic.Notation
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace LevelledHE.Statements

open Cslib.Probability

/-- `lem:majority-selections`, paper-v2 prelims.tex at f625dadd.
The predicate `correct` tests a lane for correctness for the fixed bit. A nonempty bundle is
sampled by independent uniform draws of its indices, so equal lanes at distinct indices keep
their multiplicities. A tie for an even number of selections is in the failure event.
The sharper tail keeps the floor of half the sample count. -/
def lem_majority_selections : Prop :=
  ∀ (α : Type) (B : List α) [NeZero B.length] (correct : α → Bool) (a : ℝ) (k : ℕ),
    1 / 2 < a → a ≤ 1 → 1 ≤ k →
    a * (B.length : ℝ) ≤ ((B.filter correct).length : ℝ) →
    let law := PMF.iid (PMF.uniformOfFintype (Fin B.length)) k
    let votes := fun selections : Fin k → Fin B.length =>
      (Finset.univ.filter fun i => correct (B.get (selections i))).card
    let bound := Real.exp (-(2 * (a * (k : ℝ) - ((k / 2 : ℕ) : ℝ)) ^ 2) / (k : ℝ))
    Pr[law, {selections | votes selections ≤ k / 2}] ≤ bound ∧
      bound ≤ Real.exp (-2 * (k : ℝ) * (a - 1 / 2) ^ 2) ∧
      ∀ selections, ¬ votes selections ≤ k / 2 → k < 2 * votes selections

end LevelledHE.Statements

end
