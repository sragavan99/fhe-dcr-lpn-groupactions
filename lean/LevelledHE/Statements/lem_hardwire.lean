module

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Probability.PMF.ToReal

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Cslib.Probability
open scoped BigOperators

/-- `lem:hardwire`, paper-v2 p1_cycle.tex at f625dadd. The two product laws draw the same
auxiliary variable `Z` independently of `W` and of `W'`, respectively. The functions `g` and
`g'` turn these draws into words for one randomized test (an advised test with its parameter
and advice fixed is an instance). The absolute gap is the absolute mean of the signed
conditional gap. A value in the support of `Z` attains the maximum absolute conditional gap
and bounds the absolute mean. -/
def lem_hardwire : Prop :=
  ∀ (Z W W' : Type) [Fintype Z] (p : PMF Z) (q : PMF W) (q' : PMF W')
      (A : List Bool → ProbComp Bool) (g : Z → W → List Bool) (g' : Z → W' → List Bool),
    let accept := fun (law : PMF (List Bool)) =>
      ((distinguishingGame law A).succProbability : ℝ)
    let gap := fun z => accept (q.map (g z)) - accept (q'.map (g' z))
    let mean := ∑ z, (p z).toReal * gap z
    |accept (p.bind fun z => q.map (g z)) - accept (p.bind fun z => q'.map (g' z))| = |mean| ∧
    ∃ z₀ ∈ p.support, (∀ z ∈ p.support, |gap z| ≤ |gap z₀|) ∧ |mean| ≤ |gap z₀|

end LevelledHE.Statements

end
