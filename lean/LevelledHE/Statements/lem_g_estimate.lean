module

public import LevelledHE.Defs.G.TransitionLaws

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.G

/-- `lem:g-estimate`, paper-v3 g_transition.tex at 42f397fa. If each pair of rational
score means is within `1/32` of the sine and cosine at its respective doubling, the
deterministic reconstruction returns the true label. -/
def lem_g_estimate : Prop :=
  ∀ (b order : ℕ) [NeZero order], order < 2 ^ b →
  ∀ (label : ZMod order) (means : Fin (b + 1) → ℚ × ℚ),
    (∀ i : Fin (b + 1),
      |((means i).1 : ℝ) - Real.cos (2 * Real.pi * labelTurns label i.val)| < 1 / 32 ∧
      |((means i).2 : ℝ) - Real.sin (2 * Real.pi * labelTurns label i.val)| < 1 / 32) →
    estimateLabel b order means = label

end LevelledHE.Statements
