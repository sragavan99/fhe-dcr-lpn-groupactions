module

public import LevelledHE.Statements.thm_g_levelled
public import LevelledHE.Sanity.G.Pairs

/-! Small controls for the levelled circuit, keys, hybrids and bundle law. -/

@[expose] public section

namespace LevelledHE.Sanity.G.Levelled

open Cslib Cslib.Circuits Cslib.Encoding Cslib.Probability LevelledHE.G
open LevelledHE.P2 (BooleanCircuit)
open LevelledHE.Sanity.G.Pairs (three)

abbrev small := G.params 0

def oneLiveInput : BooleanCircuit := ⟨2, Circuit.wiring nandSignature (fun _ => 0)⟩

/-- The output extension starts at zero, adds one identity at each level, and drops the
unused input wire. -/
theorem pruned_topology :
    (levelledNodes oneLiveInput 2).map (fun u => (u.1, u.2.toNat)) = [(0, 0), (1, 0), (2, 0)] ∧
    levelledOutputIndex oneLiveInput 2 = 2 ∧ (levelledNodes oneLiveInput 0).length ≠ 2 := by
  decide +kernel

theorem vote_output :
    (levelledVoteCircuit oneLiveInput 2).map (fun V =>
      (V.size, V.eval P2.levelledVoteInterpretation (fun i => i.val == 0) 0,
        V.eval P2.levelledVoteInterpretation (fun i => i.val == 1) 0)) = some (3, true, false) := by
  decide +kernel

/-- The first NAND repeats input zero. The second NAND and input two are dead.
The output NAND consumes the first NAND and input one. -/
def liveNand : BooleanCircuit := ⟨3,
  (Circuit.ofCode 3 1 ([(NandOp.nand, [0, 0]), (NandOp.nand, [1, 1]), (NandOp.nand, [3, 1])],
    [5])).getD (Circuit.wiring nandSignature (fun _ => 0))⟩

/-- Input one is extended to level one, and the output NAND is extended to level four. -/
theorem live_nand_topology :
    (levelledNodes liveNand 4).map (fun u => (u.1, u.2.toNat)) =
      [(0, 0), (0, 1), (1, 1), (1, 3), (2, 5), (3, 5), (4, 5)] ∧
    levelledOutputIndex liveNand 4 = 6 := by
  decide +kernel

theorem live_nand_vote_code :
    (levelledVoteCircuit liveNand 4).map Circuit.code =
      some ([(.identity, [0]), (.identity, [1]), (.identity, [4]), (.nand, [3, 3]),
        (.nand, [6, 5]), (.identity, [7]), (.identity, [8])], [9]) := by
  rfl

/-- Both circuits compute NAND of the negated first input and the second input. -/
theorem live_nand_vote_value :
    let inputs := List.finRange 8
    let values := [true, true, false, true, true, true, false, true]
    inputs.map (fun i => liveNand.eval (fun j => i.val.testBit j.val)) = values ∧
      (levelledVoteCircuit liveNand 4).map (fun V =>
        inputs.map (fun i => V.eval P2.levelledVoteInterpretation (fun j => i.val.testBit j.val) 0))
        = some values := by
  decide +kernel

/-- The repeated operand at level one is dispatched as a NAND with two full selection lists. -/
theorem repeated_nand_operands (p : Params) (order width : ℕ)
    (key : LevelledKeyData 4 p.dictionaryList.length (P2.QWord width)) :
    let nodes := levelledNodes liveNand 4
    let node : LevelledNode liveNand := (1, .gate ⟨0, by decide +kernel⟩)
    let bundle := List.replicate (p.nuIn nodes.length) (zeroLane p.grid)
    let input := EvalLaneInput.nand bundle bundle
    let bits := levelledSelectionBits p nodes.length
    levelledNodeLane p liveNand order bits key nodes node [] [⟨[], bundle⟩] =
      evalGateLaneProgramIn p.grid order width p.J p.v bits (key.pairs 0) input ∧
    input.selectionBits = bits ∧ bits = 2 * p.c * Nat.log2 (p.nuIn nodes.length) := by
  intro nodes node bundle input bits
  refine ⟨?_, ?_, ?_⟩
  · have positiveLevel : node.1 ≠ 0 := by decide +kernel
    have transition : node.1 - 1 < 4 := by decide +kernel
    let operand : LevelledNode liveNand := (0, .input ⟨0, by decide +kernel⟩)
    have operands : P2.levelledOperandNodes liveNand node = [operand, operand] := rfl
    have index : P2.levelledNodeIndex liveNand nodes operand = 0 := by decide +kernel
    have transitionIndex : (⟨node.1 - 1, transition⟩ : Fin 4) = 0 := rfl
    unfold levelledNodeLane
    erw [ite_eq_right positiveLevel, dite_eq_left transition]
    simp only [operands, index, transitionIndex, input]
    apply congrArg (evalGateLaneProgramIn p.grid order width p.J p.v bits (key.pairs 0))
    rw [List.getElem?_cons_zero, Option.getD_some]
  · simp only [input, EvalLaneInput.selectionBits, bundle, List.length_replicate,
      bits, levelledSelectionBits, Nat.two_mul, Nat.add_mul]
  · simp only [bits, levelledSelectionBits]

def key : LevelledKeyData 1 2 three.Point :=
  ⟨![(0, 1), (1, 2)], fun _ => ![(2, 0), (0, 2)]⟩

/-- The depth, the noninitial public level and the order of distinct pairs all survive the
codec. It rejects a missing bit and a wrong dictionary count. -/
theorem key_layout :
    let words := levelledKeyWords 2 three.pp three.pointWord key 2
    let summary := fun r : RawLevelledKey 2 =>
      (r.depth, P2.rawPointPairWord (r.data.levels (Fin.last r.depth)),
        if h : 0 < r.depth then (List.finRange 2).map (fun j => P2.rawPointPairWord (r.data.pairs ⟨0, h⟩ j))
        else [])
    words.secretKey = [false, true] ∧
    (readLevelledPublicKey 2 words.publicKey).map (fun result => result.2.2) =
      some ([false, false], [true, false]) ∧
    (readLevelledEvalKey 2 2 words.evalKey).map summary =
      some (1, [true, false, false, true], [[false, true, false, false], [false, false, false, true]]) ∧
    (readLevelledEvalKey 2 2 (words.evalKey.dropLast)).isNone = true ∧
    (readLevelledEvalKey 2 1 words.evalKey).isNone = true := by
  decide +kernel

def toyActions : LevelledActions ℕ :=
  ⟨3, 0, pure 1, fun actor point => pure ((actor + point) % 3)⟩

theorem pair_and_level :
    toyActions.point = pure 1 ∧ toyActions.level = pure (1, 1, 2) ∧
    toyActions.pair (0, 1) true = pure (1, 0) ∧ toyActions.pair (0, 1) false ≠ pure (1, 0) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change (pure (1, 2) : ProbComp (ℕ × ℕ)) ≠ pure (1, 0)
  intro eq
  cases eq

theorem depth_zero_key_sample (grid : Grid) :
    (fun sampled => (sampled.1 0, sampled.2.levels 0)) <$> sampleLevelledKey grid 0 toyActions =
      pure (1, 1, 2) := by
  simp [sampleLevelledKey, OracleComp.replicateFin, OracleComp.pi_succ, OracleComp.pi_zero,
    toyActions, LevelledActions.level, LevelledActions.point]

/-- A bad second action leaves the successful first component in place and uses the base
point for the second. The fallback is per action call. -/
theorem second_action_fallback (F : ActionFamily)
    (first : F.act (three.pp, [true, false], [false, false]) = pure [true, false])
    (second : F.act (three.pp, [false, true], [true, false]) = pure []) :
    let calls := { cappedLevelledActions F 2 three.pp 3 2 [false, false] with draw := pure 1 }
    ProbComp.eval (calls.pair ([false, false], [true, false]) true) =
      PMF.pure ([true, false], [false, false]) := by
  simp [LevelledActions.pair, cappedLevelledActions, ActionFamily.runAct,
    P2.bitNat, show writeBits 2 1 = [true, false] by decide,
    show writeBits 2 2 = [false, true] by decide, first, second]

theorem setup_failure (F : ActionFamily) (failure : F.setup small.b = pure none) :
    ProbComp.eval (levelledKeyGen F small 2) = PMF.pure (levelledFailureKeys small.b) ∧
    levelledINDCPALaw F small 2 true = PMF.pure (quantumINDCPAWord [] [] []) ∧
    (levelledFailureKeys small.b).secretKey.length = small.b := by
  simp [levelledINDCPALaw, levelledKeyGen, failure, levelledFailureKeys, levelledEnc,
    readLevelledPublicKey, P2.readFrame, PMF.pure_bind, PMF.pure_map]

theorem published_description_failure (F : ActionFamily) (bad : F.inspect [] = none) :
    levelledINDCPALawWithDescription F small 2 [] false = PMF.pure (quantumINDCPAWord [] [] []) := by
  simp [levelledINDCPALawWithDescription, levelledKeyGenWithDescription, bad, levelledFailureKeys,
    levelledEnc, readLevelledPublicKey, P2.readFrame, PMF.pure_bind, PMF.pure_map]

/-- With two transitions, forward dictionary order is kept while the higher transition is
first. The challenge targets level zero and occurs after the last pair. -/
theorem hybrid_order :
    let steps : List (LevelledHybridStep 2 2) :=
      [.pair 1 0, .pair 1 1, .pair 0 0, .pair 0 1, .challenge]
    steps.map LevelledHybridStep.index = [0, 1, 2, 3, 4] ∧
    steps.map (fun step => step.targetLevel.val) = [2, 2, 1, 1, 0] := by
  decide +kernel

/-- With no transition and a deterministic sampler, the one replacement changes only the
challenge, and both plaintexts yield the identical replaced view. -/
theorem depth_zero_hybrid (p : Params) :
    let encode := fun n : ℕ => [n == 1, n == 2]
    let pk := levelledPublicKeyWord [] encode (1, 2)
    let evk := levelledEvalKeyWord [] encode
      (⟨fun _ => (1, 2), fun i => i.elim0⟩ : LevelledKeyData 0 p.dictionaryList.length ℕ)
    sampleLevelledHybrid p 0 toyActions [] encode 0 true none =
      pure (quantumINDCPAWord pk evk [false, true, true, false]) ∧
    sampleLevelledHybrid p 0 toyActions [] encode 1 true none =
      pure (quantumINDCPAWord pk evk [true, false, true, false]) ∧
    sampleLevelledHybrid p 0 toyActions [] encode 1 true none =
      sampleLevelledHybrid p 0 toyActions [] encode 1 false none := by
  simp [sampleLevelledHybrid, OracleComp.pi_succ, OracleComp.pi_zero, toyActions,
    LevelledActions.level, LevelledActions.point, LevelledActions.pair, P2.bitNat,
    LevelledHybridStep.index, levelledEvalKeyWord, levelledPublicKeyWord, List.finRange_succ]

theorem injected_challenge (p : Params) :
    let encode := fun n : ℕ => [n == 1, n == 2]
    let pk := levelledPublicKeyWord [] encode (0, 2)
    let evk := levelledEvalKeyWord [] encode
      (⟨fun _ => (0, 2), fun i => i.elim0⟩ : LevelledKeyData 0 p.dictionaryList.length ℕ)
    let input : LevelledHybridInput 0 p.dictionaryList.length ℕ := ⟨.challenge, (0, 2), (1, 2)⟩
    sampleLevelledHybrid p 0 toyActions [] encode 0 true (some input) =
      pure (quantumINDCPAWord pk evk [true, false, false, false]) := by
  simp [sampleLevelledHybrid, OracleComp.pi_succ, OracleComp.pi_zero, toyActions,
    LevelledHybridStep.targetLevel, LevelledHybridStep.index, P2.bitNat,
    levelledEvalKeyWord, levelledPublicKeyWord, List.finRange_succ, Option.filter]

/-- Dec checks both the secret width and the delivered count, and breaks a two-lane tie
toward zero. -/
theorem delivered_decryption :
    let grid : Grid := ⟨0⟩
    let zero := zeroLane grid
    let one := { zero with outcome := true }
    levelledDec grid 2 [] (bundleWord [one, one]) = true ∧
    levelledDec grid 2 [] (bundleWord [one, zero]) = false ∧
    levelledDec grid 2 [false] (bundleWord [one, one]) = false ∧
    levelledDec grid 2 [] (bundleWord [one]) = false := by
  decide +kernel

theorem malformed_eval (F : ActionFamily) :
    (levelledScheme F).evaluate 0 [] (some oneLiveInput) [] =
      EvalProcedure.done (levelledEvalFallback small) ∧
    (levelledEvalFallback small).length = levelledOutputWidth small := by
  exact ⟨rfl, List.length_replicate⟩

/-- For a parsed key and a depth-zero circuit of the right arity, both family widths
are required to enter ordinary Eval. -/
theorem eval_key_family_widths (F : ActionFamily) (p : Params) (word : List Bool)
    (key : RawLevelledKey p.dictionaryList.length)
    (parsed : readLevelledEvalKey p.b p.dictionaryList.length word = some key) :
    let eval := levelledEval F p word (some oneLiveInput) [[], []]
    let fallback := EvalProcedure.done (levelledEvalFallback p)
    (key.pp.length ≠ F.descriptionBits p.b → eval = fallback) ∧
      (key.description.pointBits ≠ F.pointBits p.b → eval = fallback) ∧
      (key.pp.length = F.descriptionBits p.b → key.description.pointBits = F.pointBits p.b →
        eval.width = key.description.pointBits) := by
  have depth : oneLiveInput.depth = 0 := by decide +kernel
  have arity : oneLiveInput.1 = 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro wrongDescriptionWidth
    simp [levelledEval, parsed, wrongDescriptionWidth]
  · intro wrongPointWidth
    simp [levelledEval, parsed, wrongPointWidth]
  · intro descriptionWidth pointWidth
    simp [levelledEval, parsed, descriptionWidth, pointWidth, depth, arity, EvalProcedure.ofRaw]

/-- On the ordinary evaluation branch, the installed builder attaches the family's semantic action.
The equality compares dependent fields whose indices are the group's and the point's bit widths. -/
theorem eval_semantic (F : ActionFamily) (lam : ℕ) (word : List Bool) :
    let p := G.params lam
    ∀ (key : RawLevelledKey p.dictionaryList.length) (D : GroupAction p.b)
      (C : BooleanCircuit) (ciphertexts : List (List Bool)),
      readLevelledEvalKey p.b p.dictionaryList.length word = some key →
      F.description p.b key.pp = some D →
      key.description.pointBits = F.pointBits p.b →
      C.depth ≤ key.depth → C.1 = ciphertexts.length →
      ∃ h : D.pointBits = key.description.pointBits,
        HEq ((levelledScheme F).evaluate lam word (some C) ciphertexts).semantic
          (some (⟨D, h⟩ : {A : GroupAction p.b // A.pointBits = key.description.pointBits})) := by
  intro p key D C ciphertexts parsed valid pointWidth depth arity
  have supported := (F.descriptionSupport p.b key.pp).mpr ⟨D, valid⟩
  have descriptionWidth := F.descriptionWidth p.b key.pp supported
  have matchWidth := (F.pointWidth p.b key.pp D valid).trans pointWidth.symm
  let eval := levelledEvaluation p C key.description.order key.data ciphertexts
  let raw := EvalProcedure.ofRaw F p.b key.description.pointBits key.pp
    ⟨eval.qubits, (bundleWord ∘ Prod.snd) <$> eval.program⟩
  have builder : (levelledScheme F).evaluate lam word (some C) ciphertexts = raw := by
    change levelledEval F p word (some C) ciphertexts = raw
    simp [levelledEval, parsed, descriptionWidth, pointWidth, depth, arity, raw, eval]
  have semantic : raw.semantic = some ⟨D, matchWidth⟩ := by
    simp [raw, EvalProcedure.ofRaw, valid, matchWidth]
  exact ⟨matchWidth, builder.symm ▸ heq_of_eq semantic⟩

theorem generic_view (F : ActionFamily) (lam depth : ℕ) (bit : Bool) :
    (levelledScheme F).indCPALaw lam depth bit =
      levelledINDCPALaw F (G.params lam) depth bit := rfl

/-- Whole register allocation includes one output-index register for each delivered lane. -/
theorem output_slots (p : Params)
    (key : LevelledKeyData 0 p.dictionaryList.length (P2.QWord 2)) :
    (levelledEvaluation p oneLiveInput 3 key []).qubits =
      p.nuIn 1 * evalLaneQubits p.grid 2 p.J p.v (levelledSelectionBits p 1) +
        p.nu * Nat.log2 (p.nuIn 1) := by
  have count : (levelledNodes oneLiveInput 0).length = 1 := by decide +kernel
  simp [levelledEvaluation, count]

def stageWithOne : LevelledStage small.grid :=
  ⟨[true], [{zeroLane small.grid with outcome := true}]⟩

/-- Moving the ciphertext through an identity retains its own layer tag. Conditioning on the
later node sees the earlier record, but its own record belongs to the new stage. -/
theorem trace_tags_and_history :
    let run := LevelledLaneSetting.taggedTrace small oneLiveInput 1 2 [⟨[false], []⟩, stageWithOne]
    let out : Fin (levelledNodes oneLiveInput 1).length := ⟨1, by decide +kernel⟩
    let previous : Fin out.val := ⟨0, by decide +kernel⟩
    let i : Fin (small.nuIn (levelledNodes oneLiveInput 1).length) := ⟨0, by decide +kernel⟩
    ((run.historyBefore out).2 previous).1 = [false] ∧ (run.stages out).1 = [true] ∧
      (match (run.stages out).2 i with
      | .inr (layer, lane) => (layer, lane.outcome)
      | .inl _ => (0, false)) = (1, true) ∧
    (LevelledLaneSetting.outputBundle run i).outcome = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem tagged_input_control {p : Params} {L : ℕ} {C : BooleanCircuit} {D : GroupAction p.b}
    (s : LevelledLaneSetting p L C D) (i : Fin C.1) :
    s.correctLane (.inl (encodePointPair D (s.ciphertexts i))) (s.bits i) ∧
    ¬ s.correctLane (.inr (L + 1, zeroLane p.grid)) false := by
  exact ⟨⟨s.ciphertexts i, rfl, s.ciphertextShifts i⟩, fun ⟨h, _⟩ => (Nat.lt_irrefl _ h).elim⟩

/-- Each delivered marginal sees the one-lanes at the top, even when the earlier bundle
consists of zero-lanes. -/
theorem delivery_marginal (p : Params) (j : Fin p.nu) :
    let run : LevelledTrace p oneLiveInput 1 2 :=
      ⟨[], fun u => ([], fun _ => .inr (u.val, {zeroLane p.grid with outcome := u.val == 1}))⟩
    (LevelledLaneSetting.deliveryLaw run).map (fun lanes => (lanes j).outcome) = PMF.pure true := by
  dsimp only
  change (LevelledLaneSetting.deliveryLaw _).map
    (Lane.outcome ∘ (fun lanes : Fin p.nu → Lane p.grid => lanes j)) = _
  unfold LevelledLaneSetting.deliveryLaw
  rw [← PMF.map_comp, PMF.pi_map_eval, PMF.map_comp]
  exact PMF.map_const _ _

theorem small_boundary : ¬ EvalParametersReady small := by
  intro ready
  have : ¬ 2 ≤ small.v := by decide +kernel
  exact this ready.1

theorem separate_cost_terms (p : Params) :
    levelledSamplingCalls p 2 3 = 4 * (3 * (p.J + 1) + 3) ∧
    levelledSamplingError p 2 = levelledSamplingCalls p 2 1 * actionError p.b ∧
    levelledCorrectnessError p 2 3 =
      setupError p.b + levelledSamplingCalls p 2 3 * actionError p.b + levelledLaneError p := by
  exact ⟨rfl, rfl, rfl⟩

theorem formatted_arity (F : ActionFamily) (lam L : ℕ) (key : List Bool)
    (supported : (levelledScheme F).SupportedKey lam L P2.QuantumKeys.evalKey key) :
    ⟨lam, key, BooleanCircuit.enc oneLiveInput, [[], []]⟩ ∈ LevelledEvalDomain F (L, oneLiveInput) ∧
    ⟨lam, key, BooleanCircuit.enc oneLiveInput, [[]]⟩ ∉ LevelledEvalDomain F (L, oneLiveInput) := by
  simp [LevelledEvalDomain, oneLiveInput, supported]

end LevelledHE.Sanity.G.Levelled
