module

public import LevelledHE.Defs.G.LevelledEval
public import LevelledHE.Defs.LaneVotes
public import CslibFrontier.Probability.Product

/-! # The fixed-key bundle process in `lem:g-node` and `cl:g-tagged` -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Circuits Cslib.Probability
open P2 (BooleanCircuit PointPair RawPointPair)

/-- The local inequalities in `lem:g-params` used by the phase and lane correctness bounds.
The action's eventual error bounds are expressed separately by `ActionFamily.BoundsHoldAt`. -/
def EvalParametersReady (p : Params) : Prop :=
  2 ≤ p.v ∧ p.v ^ 4 + 8 ≤ p.b ∧ p.dictionaryList.length = p.J ∧ 1 ≤ p.J ∧
    p.J ≤ 2 ^ p.v ∧ 2 ^ 14 * p.J ≤ 2 ^ (p.b - 1) ∧
    actionError p.b * (p.primes.sum : ℝ) ≤ 1 / 1000

/-- The fixed description, well-formed key, permitted circuit and hidden-shift inputs of the
levelled correctness setting. -/
structure LevelledLaneSetting (p : Params) (L : ℕ) (C : BooleanCircuit) (D : GroupAction p.b) where
  key : WellFormedLevelledKey p L D
  depthPermitted : C.depth ≤ L
  bits : Fin C.1 → Bool
  ciphertexts : Fin C.1 → PointPair D.Point
  ciphertextShifts : ∀ i, HasHiddenShift D (ciphertexts i)
    (key.secrets 0 + (P2.bitNat (bits i) : D.Group))

/-- Computed lanes carry a level tag. The fixed input singletons carry unprocessed pairs. -/
abbrev LevelledTaggedLane (p : Grid) (width : ℕ) := RawPointPair width ⊕ (ℕ × Lane p)

/-- All computed nodes, including input and output nodes, have the same internal lane count
for a fixed circuit. -/
abbrev LevelledTrace (p : Params) (C : BooleanCircuit) (L width : ℕ) :=
  LaneVotes.Trace (fun _ : Fin (levelledNodes C L).length => p.nuIn (levelledNodes C L).length)
    (LevelledTaggedLane p.grid width) (List Bool)

namespace LevelledLaneSetting

variable {p : Params} {L : ℕ} {C : BooleanCircuit} {D : GroupAction p.b}
variable (s : LevelledLaneSetting p L C D)

/-- The input words used by Eval, in the original input-arity order. -/
def inputWords : List (List Bool) := List.ofFn fun i => pointPairWord D (s.ciphertexts i)

/-- The same stage and delivery procedure used by the raw evaluator at these input words. -/
def procedure : P2.Procedure p.b D.pointBits (List (LevelledStage p.grid) × List (Lane p.grid)) :=
  let data := s.key.data
  let raw := { levels := fun i => encodePointPair D (data.levels i)
               pairs := fun i j => encodePointPair D (data.pairs i j) }
  levelledEvaluation p C D.order raw s.inputWords

/-- The correctness predicate of the tagged voting process. Each computed lane is read at the
secret of its own level, and a raw pair is scored by its hidden shift at level zero. -/
def correctLane : LevelledTaggedLane p.grid D.pointBits → Bool → Prop
  | .inl raw, bit =>
    ∃ pair : PointPair D.Point, encodePointPair D pair = raw ∧
      HasHiddenShift D pair (s.key.secrets 0 + (P2.bitNat bit : D.Group))
  | .inr (layer, lane), bit =>
    ∃ h : layer < L + 1, lane.read (s.key.secrets ⟨layer, h⟩).val = bit

/-- The fixed singleton bundle at each original input of the vote circuit. -/
def inputBundles (i : Fin C.1) : List (LevelledTaggedLane p.grid D.pointBits) :=
  [.inl (encodePointPair D (s.ciphertexts i))]

/-- The clear value of a node, which is unchanged along a shared identity chain. -/
def nodeValue (node : LevelledNode C) : Bool := wireValue C.2 s.bits node.2

/-- Give each completed stage its level tag and retain its controller record. -/
def taggedTrace (p : Params) (C : BooleanCircuit) (L width : ℕ)
    (stages : List (LevelledStage p.grid)) : LevelledTrace p C L width :=
  ⟨[], fun u =>
    let node := (levelledNodes C L).get u
    let stage := stages[u.val]?.getD default
    (stage.record, fun i => .inr (node.1, stage.lanes[i.val]?.getD (zeroLane p.grid)))⟩

/-- The law of the common runner, retaining the controller record and both internal and
delivered bundles under the same fixed schedule. -/
noncomputable def executionLaw (schedule : EvalSchedule) :
    PMF (List Bool × (List (LevelledStage p.grid) × List (Lane p.grid))) :=
  Procedure.runWithSchedule D (schedule p.b D.pointBits D.pp) s.procedure

/-- The voting trace paired with the ordered vector delivered by the evaluator. -/
noncomputable def traceAndDeliveryLaw (schedule : EvalSchedule) :
    PMF (LevelledTrace p C L D.pointBits × (Fin p.nu → Lane p.grid)) :=
  (s.executionLaw schedule).map fun (_, stages, delivered) =>
    (taggedTrace p C L D.pointBits stages, fun j => delivered[j.val]?.getD (zeroLane p.grid))

/-- The finite trace used by `lem:lane-votes-generic`. The conditioning history consists of
the earlier controller records and bundles (L43). -/
noncomputable def traceLaw (schedule : EvalSchedule) : PMF (LevelledTrace p C L D.pointBits) :=
  (s.traceAndDeliveryLaw schedule).map Prod.fst

/-- The tagged bundle of a node in the trace. -/
def gateBundle {width : ℕ} (run : LevelledTrace p C L width) (u : Fin (levelledNodes C L).length) :
    List (LevelledTaggedLane p.grid width) :=
  List.ofFn (run.stages u).2

/-- An input node reads its given singleton. All later operands read existing preceding
bundles. Goodness is measured at the level of the operand. -/
def goodOperands (u : Fin (levelledNodes C L).length) (run : LevelledTrace p C L D.pointBits) :
    Prop :=
  let nodes := levelledNodes C L
  let node := nodes.get u
  if node.1 = 0 then
    ∃ h : node.2.toNat < C.1,
      LaneVotes.IsGood (7 / 10) s.correctLane (s.nodeValue node) (s.inputBundles ⟨node.2.toNat, h⟩)
  else
    ∀ operand ∈ P2.levelledOperandNodes C node,
      let j := P2.levelledNodeIndex C nodes operand
      ∃ h : j < nodes.length,
        LaneVotes.IsGood (7 / 10) s.correctLane (s.nodeValue operand) (gateBundle run ⟨j, h⟩)

/-- The ordinary, untagged goodness predicate from the correctness setting. -/
def goodBundle (u : LevelledNode C) (lanes : List (Lane p.grid)) : Prop :=
  ∃ h : u.1 < L + 1,
    LaneVotes.IsGood (7 / 10) (fun lane bit => lane.read (s.key.secrets ⟨u.1, h⟩).val = bit)
      (s.nodeValue u) lanes

/-- Reindex the trace by the gates of the corresponding voting circuit. -/
def voteTrace {gates width : ℕ} (h : gates = (levelledNodes C L).length)
    (run : LevelledTrace p C L width) :
    LaneVotes.Trace (fun _ : Fin gates => p.nuIn (levelledNodes C L).length)
      (LevelledTaggedLane p.grid width) (List Bool) :=
  ⟨run.initial, fun u => run.stages (Fin.cast h u)⟩

/-- The conditional distribution of the lanes in one node is the product of its marginals.
This is the mass formula, so the ambient type of natural-number level tags can be infinite. -/
def independentAt {width : ℕ} (u : Fin (levelledNodes C L).length)
    (law : PMF (LevelledTrace p C L width)) : Prop :=
  let lanes := law.map fun run => (run.stages u).2
  ∀ tuple, lanes tuple = ∏ i, (lanes.map (· i)) (tuple i)

/-- The output bundle stripped of its level tags, indexed by the internal lane count. -/
def outputBundle {width : ℕ} (run : LevelledTrace p C L width) :
    Fin (p.nuIn (levelledNodes C L).length) → Lane p.grid :=
  fun i =>
    let out := levelledOutputIndex C L
    if h : out < (levelledNodes C L).length then
      match (run.stages ⟨out, h⟩).2 i with
      | .inr (_, lane) => lane
      | .inl _ => zeroLane p.grid
    else zeroLane p.grid

/-- The independent delivered selections from the given complete internal trace. -/
noncomputable def deliveryLaw {width : ℕ} (run : LevelledTrace p C L width) :
    PMF (Fin p.nu → Lane p.grid) :=
  haveI : Nonempty (Fin (p.nuIn (levelledNodes C L).length)) :=
    ⟨⟨0, Nat.pow_pos (by decide)⟩⟩
  PMF.pi fun _ => (PMF.uniformOfFintype _).map (outputBundle run)

end LevelledLaneSetting

/-- The evaluation-only error term at every permitted circuit size and arity. -/
noncomputable def levelledLaneError (p : Params) : ℝ := 2 * Real.exp (-100 * (p.v ^ 2 + 1))

/-- The complete error bound, including Setup failure and the capped draws and Act calls of
KeyGen and all fresh encryptions. -/
noncomputable def levelledCorrectnessError (p : Params) (L inputs : ℕ) : ℝ :=
  setupError p.b + levelledSamplingCalls p L inputs * actionError p.b + levelledLaneError p

end LevelledHE.G
