module

public import LevelledHE.Defs.G.Pairs
public import LevelledHE.Sanity.P2.Transition

/-! Sanity checks for the action-pair formula and its ordered product law. -/

@[expose] public section

namespace LevelledHE.Sanity.G.Pairs

open LevelledHE.G Cslib Cslib.Probability

/-- The order-three additive action with its usual two-bit encoding. -/
abbrev three : GroupAction 2 := ⟨LevelledHE.Sanity.P2.Transition.three, by decide⟩

theorem directed_pair :
    actionPair three 0 1 true 1 = (1, 0) ∧
    actionPairFromPublic three 0 1 true 1 = (1, 0) ∧
    HasHiddenShift three (1, 0) 2 ∧ ¬ HasHiddenShift three (0, 1) 2 := by
  change _ ∧ _ ∧ (2 : ZMod 3) + 1 = 0 ∧ ¬ (2 : ZMod 3) + 0 = 1
  decide

theorem words :
    pointPairWord three (1, 2) = [true, false, false, true] ∧
    P2.decodePointPair 2 [true, false, false, true] = some (encodePointPair three (1, 2)) ∧
    P2.decodePointPair 2 [true, false, false] = none := by
  decide

/-- At the secret `2`, the empty monomial is one and the low-bit monomial is zero. -/
def dictionary : Fin 2 → Finset (Fin 2) := ![∅, {0}]

theorem independent_pair_draws :
    let actor := ProbComp.eval (ProbComp.uniform three.Group)
    ProbComp.eval (sampleActionPairsInOrder three dictionary 0 1 2) =
      PMF.pi fun i : Fin 2 => actor.map (actionPair three 0 1 (i.val == 0)) := by
  dsimp only
  rw [sampleActionPairsInOrder, ProbComp.eval_pi]
  congr 1
  funext i
  rw [ProbComp.eval_map]
  have h : monomialBit (2 : three.Group).val (dictionary i) = (i.val == 0) := by
    fin_cases i <;> decide
  rw [h]

end LevelledHE.Sanity.G.Pairs
