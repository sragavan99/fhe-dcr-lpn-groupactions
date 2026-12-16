module

public import LevelledHE.Defs.G.ClosedEval
public import LevelledHE.Defs.G.MultiHop
public import LevelledHE.Defs.P2.Closed
public import CslibFrontier.Probability.Product

/-! # The fixed-key lane trace and the adaptive closed experiment -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Circuits Cslib.Probability
open scoped NNReal ENNReal

/-- The probability budget for a failed Setup or a bad saved tape. Capped actors always
produce a group element, including on exhaustion. -/
noncomputable def closedKeyError (F : ActionFamily) (p : Params) : ℝ≥0 :=
  (F.setupFailure p.b).toNNReal + (actionError p.b).toNNReal

/-- The error bound for a single Eval, uniformly over the number of gates. -/
noncomputable def closedEvaluationError (p : Params) : ℝ≥0 :=
  (2 * Real.exp (-117 * ((p.v : ℝ) ^ 2 + 1))).toNNReal

/-- Convert the checked word fields to the evaluator's fixed-width point registers. -/
def ClosedKey.rawEvalKey {p : Params} (key : ClosedKey p) (width : ℕ) :
    ClosedEvalKey p.dictionaryList.length width :=
  let bits := fun (word : List Bool) (i : Fin width) => word[i.val]?.getD false
  ⟨(bits key.points.1, bits key.points.2), fun j => (bits (key.pairs j).1, bits (key.pairs j).2)⟩

/-- A lane-votes input item is either a tagged fresh pair or a lane already read at the
closed secret. All output bundles consist of lanes. -/
abbrev ClosedTaggedLane (grid : Grid) (width : ℕ) := P2.RawPointPair width ⊕ Lane grid

/-- A good key and any list of good ciphertexts of the circuit's input arity. -/
structure ClosedEvalSetting (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (C : P2.BooleanCircuit) where
  key : ClosedKey p
  keyGood : key.GoodFor F D
  bits : Fin C.1 → Bool
  ciphertexts : Fin C.1 → List Bool
  ciphertextsGood : ∀ i, key.GoodCiphertext D (ciphertexts i) (bits i)

namespace ClosedEvalSetting

variable {F : ActionFamily} {p : Params} {D : GroupAction p.b} {C : P2.BooleanCircuit}
variable (s : ClosedEvalSetting F p D C)

/-- The evaluator's normalized input. Good ciphertexts already have the required format. -/
def input (i : Fin C.1) : ClosedCiphertext p.grid D.pointBits :=
  closedEvalInput p (s.key.rawEvalKey D.pointBits) (s.ciphertexts i)

/-- The ordered live gate list with its fresh-input conversions and appended identity. -/
def gates : List ClosedGate := closedGates C fun i => (s.input i).isFresh

/-- The same completed stages as in Eval, before the final serialization. -/
def procedure : P2.Procedure p.b D.pointBits (List (ClosedStage p.grid)) :=
  closedStages p D.order D.pointBits C (s.key.rawEvalKey D.pointBits) (List.ofFn s.ciphertexts)

/-- The shape of the finite trace to which `lem:lane-votes-generic` applies. -/
abbrev Trace :=
  LaneVotes.Trace (closedLaneCount p : Fin s.gates.length → ℕ)
    (ClosedTaggedLane p.grid D.pointBits) (List Bool)

/-- A run's history contains the controller record and bundle of every preceding gate (L43). -/
noncomputable def traceLaw (schedule : EvalSchedule) : PMF s.Trace :=
  (Procedure.runWithSchedule D (schedule p.b D.pointBits D.pp) s.procedure).map fun (_, stages) =>
    ⟨[], fun u =>
      let stage := stages[u.val]?.getD default
      (stage.record, fun i => .inr (stage.lanes[i.val]?.getD (zeroLane p.grid)))⟩

/-- A fresh ciphertext enters the vote circuit as a singleton. An evaluated input already
supplies the appropriate bundle of lanes. -/
def inputBundle (i : Fin C.1) : List (ClosedTaggedLane p.grid D.pointBits) :=
  match s.input i with
  | .fresh pair => [.inl pair]
  | .evaluated lanes => lanes.map Sum.inr

/-- Correctness of one tagged item, for this closed key. -/
def correct (item : ClosedTaggedLane p.grid D.pointBits) (bit : Bool) : Prop :=
  match item with
  | .inl raw =>
    ∃ pair : P2.PointPair D.Point, encodePointPair D pair = raw ∧
      HasHiddenShift D pair ((s.key.secret : D.Group) + (P2.bitNat bit : D.Group))
  | .inr lane => lane.read s.key.secret = bit

/-- Recover the controller record and delivered ciphertext from the completed stages. -/
def outputFromTrace (run : s.Trace) : List Bool × List Bool :=
  let stages : List (ClosedStage p.grid) := (List.finRange s.gates.length).map fun u =>
    let (record, bundle) := run.stages u
    ⟨record, (List.ofFn bundle).filterMap fun item =>
      match item with
      | .inl _ => none
      | .inr lane => some lane⟩
  (stages.flatMap ClosedStage.record, closedDelivered p stages)

/-- The literal ordered vote circuit, independent lanes given each supported gate history,
and the correspondence of its output and trace to Eval. The full implementation record is
used by the multi-hop strategy; the bundle analysis conditions on the L43 history. -/
def BundleLaws (schedule : EvalSchedule) : Prop :=
  let law := s.traceLaw schedule
  let keyWord := (closedKeyWords (some s.key)).evalKey
  let proc := closedEval F p keyWord (some C) (List.ofFn s.ciphertexts)
  s.gates.length ≤ C.size + 1 ∧ law.support.Finite ∧ law.map s.outputFromTrace =
    proc.runController schedule ∧
  (∀ i, LaneVotes.IsGood (7 / 10) s.correct (s.bits i) (s.inputBundle i)) ∧
  ∃ circuit : Circuit P2.levelledVoteSignature C.1 1,
    closedVoteCircuit C (fun i => (s.input i).isFresh) = some circuit ∧
    ∃ count : circuit.size = s.gates.length,
      let plan : Cslib.Circuits.Program P2.levelledVoteSignature C.1 s.gates.length :=
        count ▸ circuit.program
      let output : Wire C.1 s.gates.length := count ▸ circuit.outputs 0
      let value := plan.trace P2.levelledVoteInterpretation s.bits
      (∃ out : Fin s.gates.length, output = .gate out ∧ out.val + 1 = s.gates.length ∧
        value (.gate out) = C.eval s.bits ∧ LaneVotes.outputCone plan out = Finset.univ) ∧
      (∀ u : Fin s.gates.length, 0 < closedLaneCount p u) ∧
      ∀ (u : Fin s.gates.length) (run : law.support),
        (∀ i,
          let wire := (plan.lines u).wires i
          LaneVotes.IsGood (7 / 10) s.correct (value wire) (run.val.bundle s.inputBundle wire)) →
        let conditional := LaneVotes.Trace.conditionBefore law u run
        let bundle := conditional.map fun run => (run.stages u).2
        bundle = PMF.pi (fun i => bundle.map fun values => values i) ∧
          ∀ i, (73 / 100 : ℝ≥0) < P2.closedEventProbability conditional
            (fun run => s.correct ((run.stages u).2 i) (value (.gate u)))

end ClosedEvalSetting

/-- The actual adaptive experiment, retaining the sampled key for correctness scoring.
The strategy sees the three serialized keys and every measurement from each Eval. -/
noncomputable def closedMultiHopRun (F : ActionFamily) (p : Params) (schedule : EvalSchedule)
    (strategy : QuantumMultiHopStrategy P2.QuantumKeys) (fuel : ℕ) :
    PMF (Option (ClosedKey p) × P2.QuantumMultiHopTrace) :=
  let E := closedScheme F
  P2.runQuantumMultiHop (ProbComp.eval (closedKeyGenWitness F p))
    (fun key bit => ProbComp.eval (E.encrypt p.lam (closedKeyWords key).publicKey bit))
    (fun key C operands => E.runEvalWithSchedule p.lam schedule (closedKeyWords key).evalKey C operands)
    p.lam [] (fun _ lam key history => strategy lam (closedKeyWords key) history) fuel

/-- Failure means that the key is bad or some occurrence is not good for its scored bit. -/
def closedMultiHopBad (F : ActionFamily) {p : Params}
    (result : Option (ClosedKey p) × P2.QuantumMultiHopTrace) : Prop :=
  match result.1 with
  | none => True
  | some key => ¬ ∃ D, key.GoodFor F D ∧
    ∀ output ∈ result.2.outputs, key.GoodCiphertext D output.1.1 output.2

/-- The probability of the bad event over the increasing finite-prefix experiment. -/
noncomputable def closedMultiHopBadProbability (F : ActionFamily) (p : Params)
    (schedule : EvalSchedule) (strategy : QuantumMultiHopStrategy P2.QuantumKeys) : ℝ≥0 :=
  ⨆ fuel, P2.closedEventProbability (closedMultiHopRun F p schedule strategy fuel) (closedMultiHopBad F)

end LevelledHE.G
