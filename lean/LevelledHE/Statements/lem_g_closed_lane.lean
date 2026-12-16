module

public import LevelledHE.Defs.G.ClosedCorrectness

@[expose] public section

namespace LevelledHE.Statements

open G Cslib.Crypto Filter
open scoped NNReal

/-- `lem:g-closed-lane`, paper-v3 g_cycle.tex at 42f397fa.
With the key and operands fixed by the preceding history, the fresh lane succeeds with
probability greater than 0.74 for an initial gate and 0.73 for NAND or identity with good
operand bundles. The probabilities include the selections and hold for every sufficiently
accurate fixed action schedule (L38, L41). -/
def lem_g_closed_lane : Prop :=
  ∀ F : ActionFamily, ∀ᶠ lam : ℕ in atTop,
    let p := G.params lam
    ∀ (D : G.GroupAction p.b) (key : ClosedKey p), key.GoodFor F D →
      let succeeds := fun (proc : P2.Procedure p.b D.pointBits (Lane p.grid)) (bit : Bool)
          (bound : ℝ≥0) =>
        Program.OnlyAction proc.program ∧
        proc.program.SupportedCalls D.toGroupAction proc.initialState ∧
        ∀ schedule : FixedSchedule p.b D.pointBits,
          FixedSchedule.HasError (D := D) schedule (actionError p.b) →
          bound < Game.succProbability
            ((Procedure.runWithSchedule D schedule proc).map
              fun (_, lane) => lane.read key.secret == bit)
      let gate := fun (capacity : ℕ) (input : EvalLaneInput p.grid) =>
        (⟨_, evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity
          (key.rawEvalKey D.pointBits).pairs input⟩ : P2.Procedure p.b D.pointBits (Lane p.grid))
      (∀ bit (pair : P2.PointPair D.Point) capacity,
        HasHiddenShift D pair ((key.secret : D.Group) + (P2.bitNat bit : D.Group)) →
        succeeds ⟨_, evalInitialLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity
          (encodePointPair D pair)⟩ bit (74 / 100)) ∧
      (∀ (left right : List (Lane p.grid)) (bit bit' : Bool) capacity,
        (∃ k : ℕ, left.length = 2 ^ k) → (∃ k : ℕ, right.length = 2 ^ k) →
        closedGoodBundle key.secret bit left → closedGoodBundle key.secret bit' right →
        (EvalLaneInput.nand left right).selectionBits ≤ capacity →
        succeeds (gate capacity (.nand left right)) (!(bit && bit')) (73 / 100)) ∧
      (∀ (bundle : List (Lane p.grid)) (bit : Bool) capacity,
        (∃ k : ℕ, bundle.length = 2 ^ k) → closedGoodBundle key.secret bit bundle →
        (EvalLaneInput.identity bundle).selectionBits ≤ capacity →
        succeeds (gate capacity (.identity bundle)) bit (73 / 100))

end LevelledHE.Statements
