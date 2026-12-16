module

public import LevelledHE.Defs.G.LevelledCorrectness
public import LevelledHE.Statements.lem_lane_votes_generic

@[expose] public section

namespace LevelledHE.Statements

open Cslib.Probability LevelledHE.G
open LevelledHE.P2 (BooleanCircuit)

open Classical in
/-- `lem:g-node`, paper-v3 g_levelled.tex at 42f397fa. The same fixed schedule is used
for every lane. Histories retain the controller record and bundles of earlier nodes
(L43). At every positive-probability history the input lanes have the product law and
each succeeds with probability greater than `0.74`. At positive levels this holds with
`0.73` whenever the operand bundles are good. The correctness indicators have the
product law used by `lem:lane-votes-generic`. -/
def lem_g_node : Prop :=
  ∀ (F : ActionFamily) (p : Params), EvalParametersReady p → F.BoundsHoldAt p.b →
  ∀ (L : ℕ) (C : BooleanCircuit) (D : GroupAction p.b), F.ValidDescription D →
  ∀ (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule),
    FixedSchedule.HasError (D := D) (schedule p.b D.pointBits D.pp) (actionError p.b) →
    let nodes := levelledNodes C L
    let law := s.traceLaw schedule
    ∀ (u : Fin nodes.length) (run : law.support),
      let node := nodes.get u
      let bit := s.nodeValue node
      node.1 = 0 ∨ s.goodOperands u run.val →
      let conditional := LaneVotes.Trace.conditionBefore law u run
      let indicators := conditional.map fun trace j => decide (s.correctLane ((trace.stages u).2 j) bit)
      LevelledLaneSetting.independentAt u conditional ∧
      indicators = PMF.pi (fun j => indicators.map (· j)) ∧
      ∀ j : Fin (p.nuIn nodes.length),
        (if node.1 = 0 then (74 : ℝ) / 100 else 73 / 100) <
          Pr[conditional, {trace | s.correctLane ((trace.stages u).2 j) bit}]

end LevelledHE.Statements
