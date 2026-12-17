module

public import LevelledHE.Defs.SE.Assumptions
public import LevelledHE.Defs.SE.Params
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.SE Filter Asymptotics

/-- `rem:se-window`, short-exponent write-up s2_assumption.tex at a7d4e8d8.
The mathematical claims here are the scale `ell ≍ v^(3/2)` and the strict lower boundary
for `ell^ε/v` to tend to infinity. The cited factoring exponent and direct-v1's exponent
are recorded arithmetically. The attack costs and their interpretation are exposition. -/
def rem_se_window : Prop :=
  ((fun v => ((paramsAtV v).ell : ℝ)) =Θ[atTop] fun v => (v : ℝ) ^ ((3 : ℝ) / 2)) ∧
  (∀ v : ℕ, (paramsAtV v).t = v ^ 4) ∧
  (∀ ε : ℝ, 0 < ε →
    (Tendsto (fun v => seddhExponent ε (paramsAtV v).ell / (v : ℝ)) atTop atTop ↔
      (2 : ℝ) / 3 < ε)) ∧
  (4 : ℝ) / (3 * (3 / 2)) = 8 / 9 ∧
  (2 : ℝ) / 3 < 3 / 4 ∧ (3 : ℝ) / 4 < 8 / 9 ∧ (8 : ℝ) / 9 < 1 ∧ (3 : ℝ) / 2 < 2

end LevelledHE.Statements

end
