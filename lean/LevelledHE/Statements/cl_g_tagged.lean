module

public import LevelledHE.Statements.lem_g_node

@[expose] public section

namespace LevelledHE.Statements

open Cslib.Circuits Cslib.Probability LevelledHE.G
open LevelledHE.P2 (BooleanCircuit)

/-- `cl:g-tagged`, paper-v3 g_levelled.tex at 42f397fa. The generic vote circuit has
one gate per scheduled node and takes the fresh ciphertexts in singleton bundles.
Its values and operands match the levelization, and tagging preserves goodness at
`a = 0.70`. The finite trace keeps the controller record and previous bundles in
evaluation order (L43). Its projection accounts for the actual ciphertext, with the
final selections having the independent uniform law given the trace. -/
def cl_g_tagged : Prop :=
  ∀ (F : ActionFamily) (p : Params), EvalParametersReady p →
  ∀ (L : ℕ) (C : BooleanCircuit) (D : GroupAction p.b), F.ValidDescription D →
  ∀ (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule),
    let nodes := levelledNodes C L
    let law := s.traceLaw schedule
    (∃ (V : Circuit P2.levelledVoteSignature C.1 1) (h : V.size = nodes.length),
      levelledVoteCircuit C L = some V ∧ V.depth ≤ L + 1 ∧ V.FanInAtMost 2 ∧
      V.eval P2.levelledVoteInterpretation s.bits 0 = C.eval s.bits ∧
      (∃ u : Fin V.size, V.outputs 0 = .gate u ∧ u.val = levelledOutputIndex C L ∧
        nodes.get (Fin.cast h u) = P2.levelledOutput C L) ∧
      ∀ (run : LevelledTrace p C L D.pointBits) (u : Fin V.size),
        let value := V.program.trace P2.levelledVoteInterpretation s.bits
        let node := Fin.cast h u
        let tagged := LevelledLaneSetting.voteTrace h run
        value (.gate u) = s.nodeValue (nodes.get node) ∧
        (s.goodOperands node run ↔ ∀ i,
          let w := (V.program.lines u).wires i
          LaneVotes.IsGood (7 / 10) s.correctLane (value w) (tagged.bundle s.inputBundles w))) ∧
    (∀ i, LaneVotes.IsGood (7 / 10) s.correctLane (s.bits i) (s.inputBundles i)) ∧
    (∀ (u : Fin nodes.length) (lanes : List (Lane p.grid)),
      let node := nodes.get u
      s.goodBundle node lanes ↔ LaneVotes.IsGood (7 / 10) s.correctLane (s.nodeValue node)
        (lanes.map fun lane => .inr (node.1, lane))) ∧
    0 < p.nuIn nodes.length ∧ law.support.Finite ∧
    (∀ r ∈ (s.executionLaw schedule).support,
      r.2.1.length = nodes.length ∧ r.2.2.length = p.nu ∧
      (∀ stage ∈ r.2.1, stage.lanes.length = p.nuIn nodes.length) ∧
      (r.2.1.flatMap LevelledStage.record).IsPrefix r.1) ∧
    s.traceAndDeliveryLaw schedule = law.bind (fun run =>
      (LevelledLaneSetting.deliveryLaw run).map (run, ·)) ∧
    let procedure := (levelledScheme F).evaluate p.lam s.key.words.evalKey (some C) s.inputWords
    procedure.runController schedule = (s.executionLaw schedule).map fun (record, _, delivered) =>
      (record, bundleWord delivered)

end LevelledHE.Statements
