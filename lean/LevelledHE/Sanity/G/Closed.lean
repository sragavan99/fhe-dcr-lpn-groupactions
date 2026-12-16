module

public import LevelledHE.Defs.G.ClosedCorrectness
public import LevelledHE.Defs.G.ClosedEfficiency
public import LevelledHE.Sanity.P2.Family
public import LevelledHE.Sanity.P2.Scheme

/-! Small action, codec, gate order and multi-hop checks for the closed construction. -/

@[expose] public section

namespace LevelledHE.Sanity.G.Closed

open LevelledHE.G Cslib Cslib.Circuits Cslib.Encoding Cslib.Probability
open LevelledHE.Sanity.P2.Scheme (deadGateCircuit identityCircuit)

abbrev two : G.GroupAction 2 := ⟨LevelledHE.Sanity.P2.Family.two, by decide⟩

def tapeCircuit : ReversibleCircuit := ⟨0, [.cnot 0 4, .cnot 2 4, .flip 5]⟩

abbrev grid : Grid := ⟨0⟩

def fixture : G.Lane grid := { zeroLane grid with outcome := true }

def publicPoints : P2.PointPair (List Bool) := (two.pointWord 1, two.pointWord 0)

def header : DescriptionHeader := ⟨2, 2, two.pointWord 0, 2⟩

def tape : List Bool := [true, false]

/-- The public and secret payloads both carry the same tape, before their fixed-width data. -/
theorem key_codecs :
    closedPublicKeyWord two.pp tape publicPoints = delimit two.pp ++ [true, false, true, true, false, true] ∧
    closedSecretKeyWord 2 two.pp tape 1 = delimit two.pp ++ [true, false, true, false] ∧
    ((decodeClosedPublicFields 2 2 [true, false, true, true, false, true]).map fun (r, (x, y)) =>
      (r, List.ofFn x, List.ofFn y)) = some (tape, publicPoints) ∧
    decodeClosedSecretFields 2 2 [true, false, true, false] = some (tape, 1) ∧
    (decodeClosedPublicFields 2 2 [true, false, true, true, false]).isNone ∧
    (decodeClosedSecretFields 2 2 [true, false, true]).isNone := by
  decide +kernel

/-- The key reader uses the public order at the requested bit length. -/
theorem raw_header (F : ActionFamily) (h : F.inspect two.pp = some header) :
    readClosedKey F 2 (closedSecretKeyWord 2 two.pp tape 1) =
      some (two.pp, header, [true, false, true, false]) ∧
    readClosedKey F 1 (closedSecretKeyWord 2 two.pp tape 1) = none := by
  have parsed : P2.readFrame (closedSecretKeyWord 2 two.pp tape 1) =
      some (two.pp, [true, false, true, false]) := by decide +kernel
  have good : closedHeader F 2 two.pp = some header := by
    unfold closedHeader
    rw [h]
    rfl
  have wrong : closedHeader F 1 two.pp = none := by
    unfold closedHeader
    rw [h]
    rfl
  constructor
  · unfold readClosedKey
    rw [parsed]
    change (closedHeader F 2 two.pp).bind (fun d => some (two.pp, d, [true, false, true, false])) = _
    rw [good]
    rfl
  · unfold readClosedKey
    rw [parsed]
    change (closedHeader F 1 two.pp).bind (fun d => some (two.pp, d, [true, false, true, false])) = _
    rw [wrong]
    rfl

/-- Both point calls use the supplied reversible circuit. The second call adds the bit
modulo the group order and acts on the public translate. -/
theorem classical_tape_actions :
    closedTapeAction 2 2 tapeCircuit 1 (two.pointWord 0) = two.pointWord 1 ∧
    closedTapePair 2 header tapeCircuit publicPoints 1 false = (two.pointWord 0, two.pointWord 1) ∧
    closedTapePair 2 header tapeCircuit publicPoints 1 true = (two.pointWord 0, two.pointWord 0) ∧
    closedTapeAction 2 2 ⟨0, []⟩ 1 (two.pointWord 0) ≠ two.pointWord 1 := by
  decide +kernel

/-- On this key the successor wraps to zero. Using the secret itself would exchange the
two outcomes, and a tape with an empty action circuit cannot write the canonical point tag. -/
theorem decrypt_successor :
    closedDecFresh 2 header tapeCircuit 1 (encodePointPair two (0, 0)) = true ∧
    closedDecFresh 2 header tapeCircuit 1 (encodePointPair two (0, 1)) = false ∧
    closedDecFresh 2 header ⟨0, []⟩ 1 (encodePointPair two (0, 0)) = false := by
  decide +kernel

/-- A correct raw width does not certify that the bit word names a point. -/
theorem tagged_formats :
    ((decodeClosedCiphertext grid 1 2 (P2.closedFreshWord ([true, false], [false, true]))).map
      (fun | .fresh pair => P2.rawPointPairWord pair | .evaluated _ => [])) =
        some [true, false, false, true] ∧
    ((decodeClosedCiphertext grid 1 2 (closedBundleWord [fixture])).map
      (fun | .fresh _ => false | .evaluated lanes => readLaneMajority 0 lanes)) = some true ∧
    (decodeClosedCiphertext grid 1 2 [true, false, false, true, false]).isNone ∧
    (decodeClosedCiphertext grid 1 2 []).isNone := by
  decide +kernel

/-- The evaluation key has an origin and translate first, followed by the ordered
dictionary fields. -/
theorem eval_key_fields :
    let fields := [true, false, false, true, true, true, false, false, false, true, true, false]
    ((decodeClosedEvalFields 2 2 fields).map (fun key =>
      P2.rawPointPairWord key.points ++
        closedPairTableWord id (fun i => (List.ofFn (key.pairs i).1, List.ofFn (key.pairs i).2)))) =
      some fields ∧ (decodeClosedEvalFields 2 2 fields.tail).isNone := by
  decide +kernel

/-- A pair with the correct hidden shift has canonical point words. A well-sized word
outside the encoding image cannot meet the same predicate. -/
theorem point_word_goodness :
    closedWordHasShift two (two.pointWord 0, two.pointWord 1) 1 ∧
    ¬ closedWordHasShift two ([false, false], two.pointWord 1) 1 := by
  unfold closedWordHasShift
  decide +kernel

/-- Seven matching reads out of ten meet the threshold. Six do not. -/
theorem bundle_threshold :
    closedGoodBundle 0 true (List.replicate 7 fixture ++ List.replicate 3 (zeroLane grid)) ∧
    ¬ closedGoodBundle 0 true (List.replicate 6 fixture ++ List.replicate 4 (zeroLane grid)) := by
  unfold closedGoodBundle
  decide +kernel

def gateFields (gate : ClosedGate) : List ℕ :=
  match gate with
  | .initial w => [0, w]
  | .nand w l r => [1, w, l, r]
  | .identity w i => [2, w, i]

/-- The dead NAND disappears, and only the fresh live input is converted. -/
theorem live_gate_order :
    (closedGates deadGateCircuit fun i => i.val == 0).map gateFields =
      [[0, 0], [1, 2, 0, 1], [1, 4, 2, 0], [2, 5, 4]] ∧
    closedGates identityCircuit (fun _ => false) = [.identity 1 0] ∧
    closedGates identityCircuit (fun _ => true) = [.initial 0, .identity 1 0] := by
  decide +kernel

/-- Operand wires select their initial-gate, already evaluated input, or earlier NAND
bundle, respectively. The NAND wire number differs from its index in the stage list. -/
theorem operand_bundles :
    let input : ℕ → ClosedCiphertext grid 2 := fun wire =>
      if wire = 1 then .evaluated [zeroLane grid] else .fresh (fun _ => false, fun _ => false)
    let gates := closedGates deadGateCircuit (fun i => (input i.val).isFresh)
    let initial : ClosedStage grid := ⟨[], [fixture]⟩
    let nand : ClosedStage grid := ⟨[], [zeroLane grid, fixture]⟩
    (closedOperandBundle input gates [initial] 0).map (fun lane => lane.read 0) = [true] ∧
    (closedOperandBundle input gates [initial] 1).map (fun lane => lane.read 0) = [false] ∧
    (closedOperandBundle input gates [initial, nand] 2).map (fun lane => lane.read 0) =
      [false, true] := by
  decide +kernel

/-- The vote circuit has the same Boolean behavior and uses the appended gate as its output. -/
theorem vote_graph :
    ((closedVoteCircuit deadGateCircuit fun i => i.val == 0).map fun C =>
      (C.size, (C.outputs 0).toNat, (List.finRange 4).map (fun i =>
        C.eval P2.levelledVoteInterpretation (fun j => i.val.testBit j.val) 0))) =
      some (4, 5, [true, false, true, true]) := by
  decide +kernel

def operands : List (G.Lane grid) := [fixture, zeroLane grid]

/-- A NAND owns both vote-index words, while an identity owns one. Repeated selection of
the same index is allowed, and the two possible index words give different lanes. -/
theorem vote_index_words :
    (EvalLaneInput.identity operands).selectionBits = 201 ∧
    (EvalLaneInput.nand operands operands).selectionBits = 402 ∧
    (evalSelectLane grid operands (fun _ => false)).read 0 = true ∧
    (evalSelectLane grid operands (fun _ => true)).read 0 = false ∧
    (List.ofFn fun i : Fin 3 =>
      (evalSelectVotes grid operands (fun j => j.val == 1) ⟨i.val, by
        change i.val < 201
        exact i.isLt.trans (by decide)⟩).read 0) =
        [true, false, true] := by
  decide +kernel

/-- The delivered lane count is independent of the circuit, even though the internal
count and selection capacity use the total number of evaluated gates. -/
theorem gate_budgets (p : G.Params) :
    closedLaneCount p (⟨0, by decide⟩ : Fin 4) = p.nuIn 4 ∧
    closedLaneCount p (Fin.last 3) = p.nu ∧
    closedSelectionCapacity p 4 = 402 * Nat.log2 (max p.nu (p.nuIn 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold closedLaneCount
    rw [ite_eq_right (by decide : 0 + 1 ≠ 4)]
  · unfold closedLaneCount
    rw [ite_eq_left (show (Fin.last 3).val + 1 = 3 + 1 by rfl)]
  · unfold closedSelectionCapacity closedLaneCapacity
    change 2 * 201 * Nat.log2 (max p.nu (p.nuIn 4)) = 402 * Nat.log2 (max p.nu (p.nuIn 4))
    rw [show 2 * 201 = 402 by decide]

/-- Even an otherwise empty stage budget accounts for the appended identity. -/
theorem final_identity_cost (p : G.Params) :
    closedEvalQubitBound p 2 0 = closedLaneCapacity p 1 *
      evalLaneQubits p.grid 2 p.J p.v (closedSelectionCapacity p 1) ∧
    closedEvalActionBound p 0 = closedLaneCapacity p 1 * max 1 p.dictionaryList.length *
      phaseTermCap p.J p.v := by
  simp only [closedEvalQubitBound, closedEvalActionBound, zero_add, one_mul, and_self]

/-- A malformed operand is the origin paired with its translate, and this creates a
fresh-input conversion even when the original output wire is an input. -/
theorem input_fallback_and_stage_slots (p : G.Params) (key : ClosedEvalKey p.dictionaryList.length 2) :
    closedEvalInput p key [] = .fresh key.points ∧
    (closedStages p 3 2 identityCircuit key [[]]).qubits =
      2 * closedLaneCapacity p 2 * evalLaneQubits p.grid 2 p.J p.v
        (closedSelectionCapacity p 2) := by
  exact ⟨rfl, rfl⟩

/-- Tagged zero lanes are returned even when the evaluation key itself is the failure word. -/
theorem failure_paths (F : ActionFamily) (p : G.Params) :
    closedEnc F p [] true = pure [] ∧ closedDec F p [] [true] = false ∧
    closedEval F p [] (some identityCircuit) [[true]] = EvalProcedure.done (closedEvalFallback p) ∧
    (closedEvalFallback p).head? = some true ∧
    (closedEvalFallback p).length = closedEvalWidth p := by
  have format : readClosedKey F p.b [] = none := rfl
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [closedEnc, format]
  · simp only [closedDec, format]
  · simp only [closedEval, format]
  · rw [closedEvalFallback, List.length_cons, List.length_replicate, closedEvalWidth, Nat.add_comm]

/-- A parseable header cannot authorize an evaluation key with either of the fixed
field widths wrong. These tests use no point-membership information. -/
theorem malformed_eval_key_widths (F : ActionFamily) (p : G.Params) (evk pp fields : List Bool)
    (desc : DescriptionHeader) (parsed : readClosedKey F p.b evk = some (pp, desc, fields)) :
    (pp.length ≠ F.descriptionBits p.b →
      closedEval F p evk (some identityCircuit) [[]] = EvalProcedure.done (closedEvalFallback p)) ∧
    (desc.pointBits ≠ F.pointBits p.b →
      closedEval F p evk (some identityCircuit) [[]] = EvalProcedure.done (closedEvalFallback p)) := by
  constructor
  · intro wrongDescription
    simp only [closedEval, parsed, wrongDescription, false_and, ite_false]
  · intro wrongPoint
    simp only [closedEval, parsed, wrongPoint, false_and, and_false, ite_false]

/-- A failing Setup produces three copies of the fixed failure word. A strategy that
stops immediately has an empty trace, and the failure remains a scored bad key. -/
theorem setup_abort (F : ActionFamily) (p : G.Params) (h : F.setup p.b = pure none) :
    ProbComp.eval (closedKeyGen F p) = PMF.pure ⟨[], [], []⟩ ∧
    closedMultiHopRun F p .exact (fun _ _ _ => none) 0 = PMF.pure (none, ⟨[], 0, true⟩) ∧
    closedMultiHopBad F (p := p) (none, ⟨[], 0, true⟩) := by
  have gen : closedKeyGenWitness F p = pure none := by simp [closedKeyGenWitness, h]
  simp [closedKeyGen, gen, closedKeyWords, closedMultiHopRun, P2.runQuantumMultiHop,
    P2.runQuantumMultiHop.go, closedMultiHopBad]

/-- Encrypt once, evaluate the identity, and allow another request only after a first
measurement outcome of one. The earlier ciphertext is referenced by occurrence. -/
def adaptiveRecordProbe : QuantumMultiHopStrategy P2.QuantumKeys := fun _ _ history =>
  match history with
  | [] => some (.encrypt true)
  | [_] => some (.evaluate identityCircuit.2 (fun _ => 0))
  | [_, (_, some (true :: _))] => some (.encrypt false)
  | _ => none

/-- The prefix carries the evaluator's full chronological record, and its first outcome
can change the strategy's stopping decision at the end of that prefix. -/
theorem adaptive_record (F : ActionFamily) (p : G.Params) (schedule : EvalSchedule) :
    closedMultiHopRun F p schedule adaptiveRecordProbe 2 =
      (ProbComp.eval (closedKeyGenWitness F p)).bind fun key =>
        let keys := closedKeyWords key
        (ProbComp.eval (closedEnc F p keys.publicKey true)).bind fun ct =>
          ((closedEval F p keys.evalKey (some identityCircuit) [ct]).runRecorded schedule).map
            fun (record, output) =>
              (key, ⟨[((ct, none), true), ((output, some record), true)], 1, !record.headD false⟩) := by
  dsimp only [closedMultiHopRun, P2.runQuantumMultiHop, P2.runQuantumMultiHop.go,
    adaptiveRecordProbe, closedScheme, QuantumScheme.runEvalWithSchedule, List.map, List.append]
  simp only [PMF.map_bind]
  congr 1
  funext key
  congr 1
  funext ct
  change PMF.map (fun trace => (key, trace))
    (((closedEval F p (closedKeyWords key).evalKey (some identityCircuit) [ct]).runRecorded
      schedule).bind _) = _
  simp only [PMF.map_bind, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext result
  obtain ⟨record, output⟩ := result
  cases record with
  | nil => rfl
  | cons head rest => cases head <;> rfl

end LevelledHE.Sanity.G.Closed
