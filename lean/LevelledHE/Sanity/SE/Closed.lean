module

public import LevelledHE.Defs.SE.ClosedCycle
public import LevelledHE.Defs.SE.ClosedTiming
public import LevelledHE.Sanity.SE.ClosedRows
public import LevelledHE.Sanity.SE.PrimeSampler
import LevelledHE.Sanity.P2.Params

@[expose] public section

namespace LevelledHE.SE.Sanity.Closed

open Cslib Cslib.Circuits Cslib.Encoding Cslib.Probability

set_option maxRecDepth 16384

/-- Explicit parameters for the key parsers and capped branches. No setup tests are run here. -/
def toyParams : SchemeParams where
  v := 3
  ell := 6
  t := 20
  y := 8
  Kstar := 16
  Plist := [7, 11]
  T := 98
  y' := 16
  Rlist := [3, 5]
  Gamma := 2
  H := 5
  Xi := 10
  A := 4
  W := fun _ => 1
  d := 1
  nu := 4

abbrev toyπ := toyParams.toTransitionParams

def toyN : ℕ := 524309 * 524341

def toyPublic : PublicData := ⟨toyN, 2, 4⟩

def toyKey : ClosedKey toyπ := ⟨toyPublic, 2, (List.range 7).map fun i => (i + 1, i + 2)⟩

theorem self_transition : toyKey.transition.src = 2 ∧ toyKey.transition.dst = 2 := ⟨rfl, rfl⟩

/-- Public, evaluation and secret keys use their three different word widths. -/
theorem key_widths : toyKey.words.pk.length = 241 ∧ toyKey.words.evk.length = 1361 ∧
    toyKey.words.sk.length = 87 := by decide +kernel

theorem key_roundtrip : readPublicKey toyπ toyKey.words.pk = some toyPublic ∧
    readSecretKey toyπ toyKey.words.sk = some (toyN, 2) := by decide +kernel

/-- The public residues are interpreted modulo `N²`. The flag and exact size both matter. -/
theorem public_key_negative_control :
    readPublicKey toyπ (publicKeyWord 20 ⟨toyN, toyN ^ 2 + 2, toyN ^ 2 + 4⟩) = some toyPublic ∧
    readPublicKey toyπ (false :: toyKey.words.pk.drop 1) = none ∧
    readPublicKey toyπ (toyKey.words.pk ++ [false]) = none ∧
    readPublicKey toyπ (publicKeyWord 20 ⟨toyN + 1, 2, 4⟩) = none := by decide +kernel

theorem table_word_roundtrip : (readClosedEvaluationKey toyπ 7 toyKey.words.evk).map TransitionData.monomials =
    some toyKey.table ∧ (readClosedEvaluationKey toyπ 6 toyKey.words.evk).isNone := by decide +kernel

theorem framed_key_output : encClosedKeys ⟨[true], [false, true], [false]⟩ =
    [true, true, false, true, false, true, true, false, false] := by decide +kernel

/-- A well-sized word may contain some invalid pairs. Eval replaces each such pair individually. -/
def oneLane : Pair := (1, 1 + toyN * (toyN / 2))

def mixed : List Bool := [oneLane, (toyN ^ 2, 1), oneLane, (1, 0)].flatMap (pairWord 20)

theorem malformed_lanes : closedInputBundle 20 4 toyN mixed = [oneLane, (1, 1), oneLane, (1, 1)] ∧
    closedInputBundle 20 4 toyN (mixed ++ [false]) = [(1, 1)] := by decide +kernel

theorem strict_majority : closedDecAt toyπ 4 toyKey.words.sk (pairWord 20 oneLane) = true ∧
    closedDecAt toyπ 4 toyKey.words.sk mixed = false ∧
    closedDecAt toyπ 4 toyKey.words.sk (mixed ++ [false]) = false ∧
    closedDecAt toyπ 4 [false] (pairWord 20 oneLane) = false := by decide +kernel

/-- A live identity above a NAND, with a live constant and a dead NAND in the original program. -/
def toyCircuit : SchemeCircuit 1 :=
  let p : Program schemeSignature 1 1 := .gate .empty ⟨.const true, Fin.elim0⟩
  let p := p.gate ⟨.nand, ![.input 0, .gate 0]⟩
  let p := p.gate ⟨.ident, fun _ => .gate 1⟩
  let p := p.gate ⟨.nand, fun _ => .input 0⟩
  ⟨p, fun _ => .gate 2⟩

theorem live_gate_schedule : (closedSchedule toyCircuit).map (fun (i, ty, _) => (i.val, ty)) = [(1, .nand), (2, .ident)] ∧
    closedGateCount toyCircuit = 3 := by decide +kernel

theorem live_gate_value : toyCircuit.eval schemeInterpretation (fun _ => true) 0 = false ∧
    toyCircuit.eval schemeInterpretation (fun _ => false) 0 = true := by decide +kernel

theorem framed_eval_input :
    encClosedEvalInput (3, [false, true], ⟨1, toyCircuit⟩, [[true], [false, true]]) =
      delimit (Turing.MultiTapeTM.encUnary 3) ++ delimit [false, true] ++
        delimit (encSchemeCircuit ⟨1, toyCircuit⟩) ++ delimit [true] ++ delimit [false, true] := rfl

/-- The wrapper preserves a constant-only Boolean circuit, even with zero external inputs. -/
theorem constant_only_d6 : (schemeOfBoolean
    (⟨.gate .empty ⟨.const true, Fin.elim0⟩, fun _ => .gate 0⟩ : Circuit Boolean.signature 0 1)).eval
      schemeInterpretation Fin.elim0 0 = true := by decide +kernel

/-- Fixed toy answers replay the unit and exponent draws after the prime stage. -/
def toyAnswers : SamplerRequest → Id (Option ℕ)
  | .unit _ 35 => some 2
  | .bits 6 => some 37
  | _ => none

theorem capped_setup_replay :
    let sample := OracleComp.interpret (m := Id) toyAnswers (drawSetupSampleAt 20 (some (5, 7)))
    let setup := sample.map fun (N, seed) => (N, baseFromSeed N (seed.getD 1))
    OracleComp.interpret (m := Id) toyAnswers (closedSecretFrom 6 setup) =
      some (⟨35, 324, 324⟩, 37) := rfl

theorem dummy_key (P : PrimeSampler) (fail : P.run toyParams.t = pure none) :
    closedKeyGenAt P toyParams = pure ⟨[false], [false], [false]⟩ := by
  simp [closedKeyGenAt, drawClosedSecret, drawModulusAndBase, drawSetup, drawSetupSample,
    drawModulus, drawPrimePair, fail, distinctPrimePair, drawSetupSampleAt, closedSecretFrom,
    DrawComp.run, cappedRun]

/-- Two calls returning the same prime take the dummy branch before unit or table draws. -/
theorem collision_dummy_key (P : PrimeSampler) (p : SchemeParams) (z : ℕ)
    (collide : P.run p.t = pure (some z)) :
    closedKeyGenAt P p = pure ⟨[false], [false], [false]⟩ := by
  simp [closedKeyGenAt, drawClosedSecret, drawModulusAndBase, drawSetup, drawSetupSample,
    drawModulus, drawPrimePair, collide, distinctPrimePair, drawSetupSampleAt, closedSecretFrom,
    DrawComp.run, cappedRun]

example : closedKeyGenAt toyCollidingSampler { toyParams with t := 3 } =
    pure ⟨[false], [false], [false]⟩ :=
  collision_dummy_key _ _ 5 rfl

theorem dummy_eval : OracleComp.interpret (m := Id) (fun _ => none)
    (closedEvalAt 1 toyParams [false] ⟨1, toyCircuit⟩ []) = List.replicate 640 false := rfl

theorem ordinary_fresh_enc : OracleComp.interpret (m := Id) (fun _ => some 0) (freshEncAt toyπ toyKey.words.pk false) =
    pairWord 20 (1, 1) := rfl

theorem dummy_fresh_enc : OracleComp.interpret (m := Id) (fun _ => some 0) (freshEncAt toyπ [false] true) =
    List.replicate 160 false := rfl

theorem clear_word_branches (P : PrimeSampler) : closedKeyGen P 1 = (pure ⟨[], [], []⟩ : ProbComp ClosedKeys) ∧
    closedDec 1 [] [true, false] = true ∧ closedCiphertextWidth 1 = 1 := by
  have h : paramsTestsPass 1 = false := by decide +kernel
  rw [closedKeyGen, closedDec, closedCiphertextWidth, h]
  exact ⟨rfl, rfl, rfl⟩

theorem clear_eval_prefix : closedEvalPrefix 1 = 1 := by decide +kernel

theorem ordinary_eval_prefix (lam : ℕ) (tests : paramsTestsPass lam = true) :
    closedEvalPrefix lam = 8 * (params lam).t * (params lam).nu + 1 := by
  simp [closedEvalPrefix, tests]

theorem clear_eval_key_supported (P : PrimeSampler) : ClosedEvalKeySupported P 1 [] ∧
    ¬ ClosedEvalKeySupported P 1 [false] := by
  have h : ¬ SetupTests 1 := of_decide_eq_false (by decide +kernel)
  simp [ClosedEvalKeySupported, (clear_word_branches P).1, h]

theorem ordinary_eval_key_supported (P : PrimeSampler) (lam : ℕ) (evk : List Bool) (tests : SetupTests lam)
    (parsed : (readClosedEvaluationKey (params lam).toTransitionParams (params lam).J evk).isSome) :
    ClosedEvalKeySupported P lam evk := Or.inr ⟨tests, parsed⟩

theorem clear_goodness : closedGood 1 [] [true] true ∧ ¬ closedGood 1 [] [true] false := by
  have h : paramsTestsPass 1 = false := by decide
  simp [closedGood, h]

theorem clear_acyclic_key (P : PrimeSampler) : acyclicKeyGen P 1 = (pure ([], []) : ProbComp (List Bool × List Bool)) := by
  have h : paramsTestsPass 1 = false := by decide
  simp [acyclicKeyGen, h]

/-- Structural replay of the actual closed runner. The singleton powers come from the
one fixed table and the selected and randomized lanes both replay a constant transition. -/
theorem closed_runner_wiring :
    let pub := toyKey.transition.pub
    let inputs := derivedInputs pub
    closedLaneWithSelections toyParams pub inputs .ident [List.replicate 33 oneLane] =
      laneWithSelections toyParams toyN (fun _ => pub) inputs .ident [List.replicate 33 oneLane] ∧
    closedLane toyParams pub inputs .nand [[oneLane], [oneLane]] =
      laneWithInputs toyParams toyN (fun _ => pub) inputs .nand [[oneLane], [oneLane]] := ⟨rfl, rfl⟩

/-- Two output lanes make two calls even when their operand and derived-input bundles coincide. -/
theorem closed_lane_repetition :
    let pub := toyKey.transition.pub
    let lane := closedLane toyParams pub (derivedInputs pub) .ident [[oneLane]]
    closedGateBundle toyParams pub (derivedInputs pub) .ident [[oneLane]] 2 = (do
      let first ← lane
      let next ← lane
      pure [first, next]) := rfl

/-- An input wire as the output still results in the appended identity. -/
theorem closed_final_identity :
    let pub := toyKey.transition.pub
    let wire : SchemeCircuit 1 := Circuit.wiring schemeSignature id
    closedEvalBundles 1 toyParams pub wire (fun _ => [oneLane]) =
      closedGateBundle toyParams pub (derivedInputs pub) .ident [[oneLane]] 4 := rfl

/-- Replay the ordinary evaluator on a wire with two malformed input lanes. The equality
checks dispatch and framing at the shared lane's entry point. -/
theorem ordinary_eval_dispatch :
    let pub := toyKey.transition.pub
    let wire : SchemeCircuit 1 := Circuit.wiring schemeSignature id
    closedEvalAt 1 toyParams toyKey.words.evk ⟨1, wire⟩ [mixed] = (do
      let B ← closedGateBundle toyParams pub (derivedInputs pub) .ident
        [[oneLane, (1, 1), oneLane, (1, 1)]] 4
      pure (B.flatMap (pairWord 20))) := by
  have parsed : readClosedEvaluationKey toyπ toyParams.J toyKey.words.evk =
      some ⟨toyN, toyKey.table⟩ := by
    apply Option.map_injective (f := fun data : TransitionData => (data.N, data.monomials))
    · rintro ⟨N, table⟩ ⟨N', table'⟩ h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rfl
    · decide +kernel
  have inputs : (fun i : Fin 1 => closedInputBundle 20 4 toyN ([mixed].getD i [])) =
      fun _ => [oneLane, (1, 1), oneLane, (1, 1)] := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact malformed_lanes.1
  simp only [closedEvalAt, parsed]
  change (do
    let B ← closedEvalBundles 1 toyParams toyKey.transition.pub (Circuit.wiring schemeSignature id)
      (fun i : Fin 1 => closedInputBundle 20 4 toyN ([mixed].getD i []))
    pure (B.flatMap (pairWord 20))) = _
  rw [inputs]
  rfl

theorem clear_eval : OracleComp.interpret (m := Id) (fun _ => none)
    (closedEval 1 [] ⟨1, toyCircuit⟩ [[true, false]]) = [false] := rfl

theorem clear_stop (P : PrimeSampler) : closedMultiHopRun P 1 (fun _ _ _ => none) 0 =
    (pure (⟨[], [], []⟩, ⟨[], 0, true⟩) : ProbComp (ClosedKeys × MultiHopTrace)) := rfl

theorem clear_wrapper (P : PrimeSampler) : (closedScheme P).keyGen 1 = (pure ([], []) : ProbComp (List Bool × List Bool)) :=
  rfl

theorem wrapper_keygen (P : PrimeSampler) (lam : ℕ) : (closedScheme P).keyGen lam =
    (fun keys => (keys.pk ++ keys.evk, keys.sk)) <$> closedKeyGen P lam := rfl

/-- The wrapper separates the two raw public keys at the public-key width and uses the
shared Boolean-to-NAND compilation for the evaluation circuit. -/
theorem wrapper_key_split (P : PrimeSampler) (lam : ℕ) (keys : ClosedKeys)
    (width : keys.pk.length = 1 + 12 * (params lam).t)
    (C : Σ m, Circuit Boolean.signature m 1) (cs : List (List Bool)) (b : Bool) :
    (closedScheme P).encrypt lam (keys.pk ++ keys.evk) b = (freshEnc lam keys.pk b).run ∧
    (closedScheme P).evaluate lam (keys.pk ++ keys.evk) C cs =
      (closedEval lam keys.evk ⟨C.1, schemeOfBoolean C.2⟩ cs).run := by
  constructor
  · change (freshEnc lam ((keys.pk ++ keys.evk).take (1 + 12 * (params lam).t)) b).run = _
    rw [List.take_left' width]
  · change (closedEval lam ((keys.pk ++ keys.evk).drop (1 + 12 * (params lam).t))
      ⟨C.1, schemeOfBoolean C.2⟩ cs).run = _
    rw [List.drop_left' width]

theorem wrapper_decryption (P : PrimeSampler) : (closedScheme P).decrypt = closedDec := rfl

/-- A real comparison pair and seven independently specified toy table rows. -/
def toyView : KeyCycleView :=
  ⟨⟨35, 324, 324⟩,
    [(324, 639), (851, 11), (99, 99), (226, 786), (949, 949), (1, 1), (324, 639)],
    seddhRealPairAt 35 324 37 2⟩

theorem table_replay_agrees : toyView.table = ClosedRows.distinctRows := ClosedRows.distinct_values.symm

def toyCycleWord : List Bool := encKeyCycleView 20 toyView

theorem cycle_widths_and_roundtrip : toyCycleWord.length = keyCycleViewWidth 20 7 ∧
    (keyCycleReformat 20 toyCycleWord).length = closedViewWidth 20 7 ∧
    keyCycleUnformat 20 (keyCycleReformat 20 toyCycleWord) = toyCycleWord := by decide +kernel

theorem cycle_flags : (keyCycleReformat 20 toyCycleWord).headD false = true ∧
    ((keyCycleReformat 20 toyCycleWord).drop 241).headD false = true := by decide +kernel

theorem cycle_big_endian :
    let word := encKeyCycleBigEndian 2 ⟨⟨11, 2, 5⟩, [(3, 6)], (7, 9)⟩
    word.length = 52 ∧
      word.take 12 = [true, false, true, true, false, false, false, false, false, false, true, false] ∧
      word.drop 44 = [false, false, false, false, true, false, false, true] := by decide +kernel

theorem cycle_bitmask_rows :
    let π := { toyπ with ell := 4, d := 2 }
    keyCycleDictionaryByMask π =
      [∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, {3}, {0, 3}, {1, 3}, {2, 3}] ∧
      keyCycleDictionaryByMask π ≠ dictionaryList π := by
  have order : dictionaryList { toyπ with ell := 4, d := 2 } =
      [∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] :=
    LevelledHE.Sanity.P2.Params.capped_dictionary_order
  simp (disch := decide +kernel) only [keyCycleDictionaryByMask, order,
    List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
    List.orderedInsert_nil, ite_eq_left, ite_eq_right]
  decide +kernel

theorem cycle_challenge_sides : keyCycleChallenge false 35 324 37 = seddhRealPair 35 324 37 ∧
    keyCycleChallenge true 35 324 37 = seddhRandomPair 35 324 := ⟨rfl, rfl⟩

theorem cycle_cpa_challenge : keyCycleCpaChallenge true 35 324 37 =
    (uniformRange 1225).map (encryptPair 35 324 324 17) := rfl

theorem capped_view_words :
    closedViewWord 20 7
      ⟨publicKeyWord 20 toyView.publicData, closedEvaluationWord 20 toyView.publicData toyView.table, []⟩
      (pairWord 20 toyView.challenge) = keyCycleReformat 20 toyCycleWord ∧
    closedViewWord 20 7 ⟨[false], [false], [false]⟩ (List.replicate 160 false) =
      List.replicate (closedViewWidth 20 7) false ∧
    acyclicViewWord 20 (publicKeyWord 20 toyView.publicData) (pairWord 20 toyView.challenge) =
      true :: keyCycleProjection 20 7 toyCycleWord := by decide +kernel

theorem clear_capped_views (P : PrimeSampler) : closedINDCPALaw P 1 true = PMF.pure [true] ∧
    acyclicINDCPALaw P 1 false = PMF.pure [false] := by
  have h : paramsTestsPass 1 = false := by decide
  simp [closedINDCPALaw, acyclicINDCPALaw, clear_acyclic_key, closedKeyGen, freshEnc, h, DrawComp.run, cappedRun]

theorem cycle_projection : keyCycleProjection 20 7 toyCycleWord =
    encSEDDHInput 20 (35, 324, 324, toyView.challenge.1, toyView.challenge.2) ∧
    keyCycleProjection 20 6 toyCycleWord ≠ keyCycleProjection 20 7 toyCycleWord := by decide +kernel

theorem cycle_message_shift : keyCycleShift 20 toyCycleWord =
    encKeyCycleView 20 { toyView with challenge := encryptPair 35 324 324 17 2 } ∧
    keyCycleShift 20 toyCycleWord ≠ toyCycleWord := by decide +kernel

theorem cycle_failed_tests (P : PrimeSampler) :
    keyCycleGame P 1 false = PMF.pure [] ∧ keyCycleGame P 1 true = PMF.pure [] ∧
    keyCycleCpaGame P 1 false = PMF.pure [] ∧ keyCycleCpaGame P 1 true = PMF.pure [] := by
  have h : paramsTestsPass 1 = false := by decide +kernel
  simp [keyCycleGame, keyCycleCpaGame, keyCycleGameWith, h]

theorem cycle_uncertified_length (P : PrimeSampler) (lam : ℕ) (b : Bool)
    (tests : paramsTestsPass lam = true) (off : (params lam).t ∉ P.lengths) :
    keyCycleGame P lam b = PMF.pure [] ∧ keyCycleCpaGame P lam b = PMF.pure [] := by
  simp [keyCycleGame, keyCycleCpaGame, keyCycleGameWith, tests, off, SchemeParams.toTransitionParams]

theorem cycle_uncertified_advantage (P : PrimeSampler) (lam : ℕ) (A : List Bool → ProbComp Bool)
    (tests : paramsTestsPass lam = true) (off : (params lam).t ∉ P.lengths) :
    keyCycleAdvantage P lam A = 0 ∧ keyCycleCpaAdvantage P lam A = 0 := by
  obtain ⟨real, cpaFalse⟩ := cycle_uncertified_length P lam false tests off
  obtain ⟨random, cpaTrue⟩ := cycle_uncertified_length P lam true tests off
  simp [keyCycleAdvantage, keyCycleCpaAdvantage, wordAdvantage, real, random, cpaFalse, cpaTrue]

/-- The cycle assumption is vacuous when no prime length is certified. The fourth-power
coverage in `thm:se-fhe` excludes this case. -/
theorem cycle_assumption_of_empty_lengths (P : PrimeSampler) (empty : P.lengths = ∅) :
    KeyCycleAssumption P := by
  have law (lam : ℕ) (b : Bool) : keyCycleGame P lam b = PMF.pure [] := by
    simp [keyCycleGame, keyCycleGameWith, empty]
  simp only [KeyCycleAssumption, law]
  exact Cslib.Crypto.NonuniformlyIndistinguishable.refl _

/-- An empty certificate set fails the coverage premise of the headline. -/
theorem cycle_no_coverage_of_empty_lengths (P : PrimeSampler) (empty : P.lengths = ∅) :
    ¬ ∃ t₁, P.CoversFourthPowersFrom t₁ := by
  rintro ⟨t₁, covers⟩
  have member := covers t₁ (Nat.le_pow (by decide : 0 < 4))
  simp [empty] at member

theorem cycle_certified_length (P : PrimeSampler) (lam : ℕ) (b : Bool)
    (tests : paramsTestsPass lam = true) (inside : (params lam).t ∈ P.lengths) :
    let p := params lam
    keyCycleGame P lam b =
      (keyCycleView P p.toTransitionParams (keyCycleChallenge b)).map (encKeyCycleView p.t) ∧
    keyCycleCpaGame P lam b =
      (keyCycleView P p.toTransitionParams (keyCycleCpaChallenge b)).map (encKeyCycleView p.t) := by
  simp [keyCycleGame, keyCycleCpaGame, keyCycleGameWith, tests, inside, SchemeParams.toTransitionParams]

theorem ordinary_eval_entry (lam : ℕ) (evk : List Bool) (C : Σ m, SchemeCircuit m)
    (cs : List (List Bool)) (tests : paramsTestsPass lam = true) :
    closedEval lam evk C cs = closedEvalAt lam (params lam) evk C cs ∧
      closedCiphertextWidth lam = 8 * (params lam).t * (params lam).nu := by
  simp [closedEval, closedCiphertextWidth, tests]

end LevelledHE.SE.Sanity.Closed

end
