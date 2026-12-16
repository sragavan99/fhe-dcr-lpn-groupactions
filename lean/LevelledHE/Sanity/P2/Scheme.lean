module

public import LevelledHE.Defs.P2.MultiHop
public import LevelledHE.Defs.P2.SchemeEfficiency
public import LevelledHE.Sanity.P2.Family
public import LevelledHE.Sanity.P2.Procedures
public import LevelledHE.Sanity.P2.Quantum
public import CslibFrontier.Crypto.Negligible.Basic

/-!
# Sanity checks of the scheme syntax and multi-hop execution

The toy Eval measures a fresh qubit and uses the result in its ciphertext. The adaptive
strategy reads the recorded outcome of a repeated-operand NAND to decide whether to ask for
another encryption.
-/

@[expose] public section

namespace LevelledHE.Sanity.P2.Scheme

open LevelledHE.P2 Cslib Cslib.Circuits Cslib.Crypto Cslib.Encoding Cslib.Probability
open LevelledHE.Sanity.P2.Family (two)
open LevelledHE.Sanity.P2.Primitives (bit)
open LevelledHE.Sanity.P2.Procedures (identityImplementation rotatedCode scheduleProbe
  schedule_probe_exact_basis schedule_probe_implemented_basis selectedRead selected_read_error_at_least_half)
open LevelledHE.Sanity.P2.Quantum (measure_basis reindex_basis tensor_basis)
open Turing.MultiTapeTM (encUnary encUnary_apply ComputableInPolyTime)
open scoped NNReal

def identityCircuit : BooleanCircuit := ⟨1, Circuit.wiring nandSignature (fun _ => 0)⟩

def nandCircuit : Circuit nandSignature 2 1 :=
  (Circuit.ofCode 2 1 ([(NandOp.nand, [0, 1])], [2])).getD
    (Circuit.wiring nandSignature (fun _ => 0))

def deadGateCircuit : BooleanCircuit := ⟨2,
  (Circuit.ofCode 2 1 ([(NandOp.nand, [0, 1]), (NandOp.nand, [1, 1]), (NandOp.nand, [2, 0])], [4])).getD
    (Circuit.wiring nandSignature (fun _ => 0))⟩

theorem circuit_decoder :
    (BooleanCircuit.decode (BooleanCircuit.enc identityCircuit)).isSome ∧
    (BooleanCircuit.decode (BooleanCircuit.enc identityCircuit ++ [true])).isNone ∧
    (BooleanCircuit.decode (BooleanCircuit.enc ⟨2, nandCircuit⟩)).map
      (fun C => (C.size, C.depth, C.eval fun _ => true)) = some (3, 1, false) := by
  decide

def testKeys : QuantumKeys := ⟨[true], [false, true], [true, false, true]⟩

def clearOutput (C : Option BooleanCircuit) (ciphertext : List (List Bool)) : Bool :=
  (C.map fun circuit => circuit.eval fun i => (ciphertext[i.val]?.getD []).headD false).getD false

def toy : QuantumFHEScheme where
  setup _ := ⟨2, two⟩
  keyGen _ _ _ := pure testKeys
  encrypt _ _ _ b := pure [b]
  decrypt _ _ _ word := word.headD false
  evaluate _ _ _ C words :=
    ⟨1, .measure 0 fun bit => .done [bit ^^ clearOutput C words]⟩

theorem key_encoding :
    encQuantumKeys testKeys = encProd encBits (encProd encBits encBits)
      ([true], [false, true], [true, false, true]) := rfl

theorem toy_keys (lam : ℕ) : toy.keyLaw lam () = PMF.pure testKeys := by
  simp [QuantumScheme.keyLaw, toy]

theorem toy_setup (lam : ℕ) : toy.pp lam = two.pp := rfl

private theorem eval_toy (lam : ℕ) (evk : List Bool) (C : Option BooleanCircuit)
    (ciphertext : List (List Bool)) :
    (toy.evaluate (toy.pp lam) lam evk C ciphertext).runExact (toy.setup lam).2 =
      PMF.pure ([false], [clearOutput C ciphertext]) := by
  unfold Procedure.runExact Procedure.initialState Program.runExact
  change (((LevelledHE.P2.Density.basis (fun _ : Fin 1 => false)).measure
      (fun w => w 0)).bind fun (b, ρ) =>
        PMF.pure ([b], [b ^^ clearOutput C ciphertext], ρ)).map
      (fun (h, c, _) => (h, c)) = _
  rw [measure_basis, PMF.pure_bind, PMF.pure_map]
  simp

theorem toy_eval_raw :
    toy.runEvalRaw 3 testKeys.evalKey (BooleanCircuit.enc identityCircuit) [[true]] =
      PMF.pure ([false], [true]) ∧
    toy.runEvalRaw 3 testKeys.evalKey (BooleanCircuit.enc identityCircuit ++ [true]) [[true]] =
      PMF.pure ([false], [false]) := by
  constructor <;> rw [QuantumScheme.runEvalRaw, QuantumScheme.evaluateRaw, eval_toy] <;> rfl

theorem toy_correctness_experiment :
    toy.correctnessGame 3 () identityCircuit [true] = PMF.pure false := by
  rw [QuantumScheme.correctnessGame, QuantumScheme.correctnessGameWithSchedule, toy_keys, PMF.pure_bind]
  have hc : ProbComp.eval ([true].mapM (toy.encrypt (toy.pp 3) 3 testKeys.publicKey)) =
      PMF.pure [[true]] := by simp [toy]
  rw [hc, PMF.pure_bind]
  dsimp only
  rw [QuantumScheme.runEvalWithSchedule_exact, QuantumScheme.runEval,
    eval_toy, PMF.pure_map]
  rfl

section ScheduledEval

private def probeScheme : QuantumFHEScheme :=
  { toy with evaluate := fun _ _ _ _ _ => ⟨1, scheduleProbe.bind fun b => .done [b]⟩ }

private def probeImplementation {input retained outcomes : ℕ}
    (code : PrimitiveCode 2 2 input retained outcomes) : CircuitImplementation input retained outcomes :=
  match code with
  | .fourier => identityImplementation 2
  | .action => identityImplementation 6
  | .rotated _ _ => selectedRead false

private def probeSchedule : probeScheme.Schedule 1 := .implemented probeImplementation

private theorem probe_keys : probeScheme.keyLaw 1 () = PMF.pure testKeys := toy_keys 1

private theorem probe_fresh_ciphertexts :
    ProbComp.eval ([false].mapM (probeScheme.encrypt (probeScheme.pp 1) 1 testKeys.publicKey)) =
      PMF.pure [[false]] := by simp [probeScheme, toy]

/-- Eval exposes its ordinary measurement, the designated ancilla measurement and the
implementation's internal input measurement in execution order. -/
private theorem probe_eval_record :
    probeScheme.runEvalWithSchedule 1 probeSchedule testKeys.evalKey identityCircuit [[false]] =
      PMF.pure ([false, false, false], [false]) := by
  change (((scheduleProbe.bind (fun b => .done [b])).runImplemented
    (fun _ _ {_ _ _} code => probeImplementation code) (Density.basis (bit false)) 0 [] []).map
      (fun (_, record, output, _) => (record, output))) = _
  rw [schedule_probe_implemented_basis _ _ false false 0 [] [] rfl, PMF.pure_map]
  rfl

/-- On honest inputs the exact schedule qualifies, but this fixed circuit deviates by at least
one half at the rotated call. The prescribed error here is one sixteenth. -/
private theorem probe_eval_precision :
    probeScheme.HonestEvalImplementationsHaveError 1 .exact () identityCircuit [false] ∧
    ¬ probeScheme.HonestEvalImplementationsHaveError 1 probeSchedule () identityCircuit [false] := by
  refine ⟨probeScheme.honestEvalImplementationsHaveError_exact _ _ _ _, ?_⟩
  intro precise
  have fresh : [[false]] ∈ (ProbComp.eval
      ([false].mapM (probeScheme.encrypt (probeScheme.pp 1) 1 testKeys.publicKey))).support := by
    rw [probe_fresh_ciphertexts, PMF.mem_support_pure_iff]
  have error := precise testKeys (by simp [probe_keys]) [[false]] fresh
  have callError : rotatedCode.HasError two rfl (selectedRead false)
      (QuantumScheme.evalImplementationError 1) := (error false).1
  have lower := selected_read_error_at_least_half _ callError
  norm_num [QuantumScheme.evalImplementationError, show logLam 1 = 2 by decide] at lower

/-- At an encryption of false, the implemented Eval always decrypts correctly while exact
Eval gives a fair bit. This uses the schedule passed through the correctness experiment. -/
private theorem probe_correctness_game :
    probeScheme.correctnessGameWithSchedule 1 probeSchedule () identityCircuit [false] =
      PMF.pure false ∧
    probeScheme.correctnessGameWithSchedule 1 .exact () identityCircuit [false] =
      PMF.uniformOfFintype Bool := by
  constructor
  · rw [QuantumScheme.correctnessGameWithSchedule, probe_keys, PMF.pure_bind, probe_fresh_ciphertexts,
      PMF.pure_bind, probe_eval_record, PMF.pure_map]
    rfl
  · rw [QuantumScheme.correctnessGameWithSchedule, probe_keys, PMF.pure_bind, probe_fresh_ciphertexts,
      PMF.pure_bind, QuantumScheme.runEvalWithSchedule_exact, QuantumScheme.runEval]
    change ((⟨1, scheduleProbe.bind (fun b => .done [b])⟩ : Procedure 2 2 (List Bool)).runExact two).map _ = _
    rw [schedule_probe_exact_basis, PMF.map_comp]
    have reported : (fun b : Bool =>
        probeScheme.decrypt (probeScheme.pp 1) 1 testKeys.secretKey [b] !=
          identityCircuit.eval (fun i => ([false] : List Bool)[i.val]?.getD false)) = id := by
      funext b
      cases b <;> rfl
    simp only [Function.comp_def, reported, PMF.map_id]

end ScheduledEval

def evalInput : QuantumEvalInput :=
  ⟨two.pp, 3, testKeys.evalKey, BooleanCircuit.enc identityCircuit, [[true]]⟩

theorem evaluator_input_encoding :
    encQuantumEvalInput evalInput =
      encProd encBits (encProd Turing.MultiTapeTM.encUnary
        (encProd encBits (encProd encBits (encList encBits))))
        (two.pp, 3, testKeys.evalKey, BooleanCircuit.enc identityCircuit, [[true]]) ∧
    encQuantumControllerInput ([true], 3, [false, true]) =
      encProd encBits (encProd encNat encBits) ([true], 3, [false, true]) := ⟨rfl, rfl⟩

theorem encoded_algorithm_wrappers :
    ProbComp.eval (toy.keyGenOn (two.pp, 3, ())) = PMF.pure testKeys ∧
    ProbComp.eval (toy.encryptOn (two.pp, 3, testKeys.publicKey, true)) = PMF.pure [true] ∧
    toy.decryptOn (two.pp, 3, testKeys.secretKey, [false, true]) = false ∧
    (toy.evaluateOn evalInput).runExact two = PMF.pure ([false], [true]) := by
  refine ⟨by simp [QuantumScheme.keyGenOn, toy], by simp [QuantumScheme.encryptOn, toy], rfl, ?_⟩
  exact toy_eval_raw.1

theorem indcpa_serialization :
    toy.indCPAFlatLaw 3 () true = PMF.pure (two.pp ++ [true, false, true, true]) ∧
    toy.indCPALaw 3 () false =
      PMF.pure (quantumINDCPAFramedWord two.pp 3 [true] [false, true] [false]) := by
  constructor
  · rw [QuantumScheme.indCPAFlatLaw, QuantumScheme.indCPALawUsing, toy_keys, PMF.pure_bind, toy_setup]
    simp [toy, quantumINDCPAWord, testKeys, PMF.pure_map]
  · rw [QuantumScheme.indCPALaw, QuantumScheme.indCPALawUsing, toy_keys, PMF.pure_bind, toy_setup]
    simp [toy, testKeys, PMF.pure_map]

theorem padding_separator :
    QuantumTest.padInput 8 [] ≠ QuantumTest.padInput 8 [false] ∧
    QuantumTest.Fits 8 (PMF.pure [false]) ∧ ¬ QuantumTest.Fits 2 (PMF.pure [false]) := by
  simp [QuantumTest.Fits]
  decide

private def challengeWord (lam : ℕ) (b : Bool) : List Bool :=
  quantumINDCPAFramedWord two.pp lam testKeys.publicKey testKeys.evalKey [b]

private def challengePrefix (lam : ℕ) : List Bool :=
  quantumINDCPAFramedWord two.pp lam testKeys.publicKey testKeys.evalKey []

private theorem challenge_word_suffix (lam : ℕ) (b : Bool) :
    challengeWord lam b = challengePrefix lam ++ [b] := by
  simp [challengeWord, challengePrefix, quantumINDCPAFramedWord, List.append_assoc]

private theorem challenge_wire_lt (lam : ℕ) :
    2 * (challengePrefix lam).length + 1 < (delimit (challengeWord lam false)).length := by
  rw [challenge_word_suffix]
  simp

private def readChallengeCircuit (lam : ℕ) : QuantumCircuit (delimit (challengeWord lam false)).length where
  steps := [(none, .measure (2 * (challengePrefix lam).length + 1))]
  valid_op i := by fin_cases i; exact challenge_wire_lt lam
  valid_control i _ _ := by fin_cases i; simp

private noncomputable def readChallenge (lam : ℕ) : QuantumTest where
  inputQubits := (delimit (challengeWord lam false)).length
  adviceQubits := 0
  workQubits := 0
  circuit := readChallengeCircuit lam
  advice := Density.basis Fin.elim0
  output := ⟨⟨0, by simp [readChallengeCircuit]⟩, by simp [readChallengeCircuit, ElementaryOp.isMeasurement]⟩

private theorem read_challenge_size : QuantumTest.PolynomialSize readChallenge := by
  have bound := (PolynomiallyBounded.const 4).mul PolynomiallyBounded.id
  have affine := bound.add (PolynomiallyBounded.const (4 * two.pp.length + 24))
  have size (lam : ℕ) : (readChallenge lam).size = 4 * lam + (4 * two.pp.length + 24) := by
    change (delimit (challengeWord lam false)).length + 1 = _
    simp [challengeWord, quantumINDCPAFramedWord, testKeys, encUnary_apply]
    omega
  unfold QuantumTest.PolynomialSize
  simpa only [size] using affine

set_option backward.isDefEq.respectTransparency false in
private theorem read_challenge_initial (lam : ℕ) (w : List Bool) :
    (readChallenge lam).initialState w =
      Density.basis (fun i : Fin (delimit (challengeWord lam false)).length => w[i.val]?.getD false) := by
  change ((((Density.basis (fun i : Fin (delimit (challengeWord lam false)).length => w[i.val]?.getD false)).tensor
    (Density.basis (Fin.elim0 : QWord 0))).reindex (splitWord _ 0)).tensor
    (Density.basis (fun _ : Fin 0 => false))).reindex (splitWord _ 0) = _
  simp only [tensor_basis, reindex_basis]
  have unsplit {n : ℕ} (input : QWord n) (empty : QWord 0) : (splitWord n 0).symm (input, empty) = input := by
    apply (splitWord n 0).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (by funext i; rfl) (Subsingleton.elim _ _)
  rw [unsplit, unsplit]

private theorem read_challenge_wire (lam : ℕ) (w : List Bool) :
    (readChallenge lam).run w = PMF.pure (w[2 * (challengePrefix lam).length + 1]?.getD false) := by
  let x : QWord (delimit (challengeWord lam false)).length := fun i => w[i.val]?.getD false
  let wire : Fin (delimit (challengeWord lam false)).length := ⟨_, challenge_wire_lt lam⟩
  rw [QuantumTest.run, read_challenge_initial]
  change ((readChallengeCircuit lam).outputLaw [(readChallenge lam).output] (Density.basis x)).map _ = _
  rw [QuantumCircuit.outputLaw, tensor_basis]
  have history : (readChallengeCircuit lam).run (Density.basis (x, ())) =
      PMF.pure ([some (x wire)], Density.basis (x, ())) := by
    have indices : List.finRange (readChallengeCircuit lam).steps.length =
        [⟨0, by simp [readChallengeCircuit]⟩] := rfl
    rw [QuantumCircuit.run, indices]
    simp only [List.foldl_cons, List.foldl_nil, PMF.pure_bind]
    change (QuantumCircuit.runOp (.measure wire.val) wire.isLt (Density.basis (x, ()))).map
      (fun (outcome, post) => ([outcome], post)) = _
    simp [QuantumCircuit.runOp, measure_basis, PMF.pure_map]
  change (((readChallengeCircuit lam).run (Density.basis (x, ()))).map _).map _ = _
  rw [history, PMF.pure_map, PMF.pure_map]
  rfl

private theorem challenge_delimited_bit (before : List Bool) (b : Bool) :
    (delimit (before ++ [b]))[2 * before.length + 1]? = some b := by
  induction before with
  | nil => rfl
  | cons bit before ih =>
    change (true :: bit :: delimit (before ++ [b]))[2 * (before.length + 1) + 1]? = some b
    have index : 2 * (before.length + 1) + 1 = (2 * before.length + 1) + 1 + 1 := by omega
    rw [index, List.getElem?_cons_succ, List.getElem?_cons_succ, ih]

private theorem challenge_framed_law (lam : ℕ) (b : Bool) :
    toy.indCPALaw lam () b = PMF.pure (challengeWord lam b) := by
  rw [QuantumScheme.indCPALaw, QuantumScheme.indCPALawUsing, toy_keys, PMF.pure_bind, toy_setup]
  simp [challengeWord, toy, PMF.pure_map]

private theorem challenge_fits (lam : ℕ) (b : Bool) :
    (delimit (challengeWord lam b)).length = (readChallenge lam).inputQubits := by
  change (delimit (challengeWord lam b)).length = (delimit (challengeWord lam false)).length
  rw [challenge_word_suffix, challenge_word_suffix]
  simp

private theorem read_challenge_bit (lam : ℕ) (b : Bool) :
    (readChallenge lam).run (QuantumTest.padInput (readChallenge lam).inputQubits (challengeWord lam b)) =
      PMF.pure b := by
  rw [read_challenge_wire, QuantumTest.padInput, ← challenge_fits lam b]
  simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
  rw [challenge_word_suffix, challenge_delimited_bit]
  rfl

/-- Measuring the ciphertext bit of the framed input distinguishes the toy IND-CPA laws
with advantage one at every security parameter. -/
theorem toy_insecure : ¬ toy.INDCPA (fun _ => ()) := by
  intro secure
  have fits : ∀ᶠ lam in Filter.atTop,
      QuantumTest.Fits (readChallenge lam).inputQubits (toy.indCPALaw lam () false) ∧
      QuantumTest.Fits (readChallenge lam).inputQubits (toy.indCPALaw lam () true) := by
    have fits_bit (lam : ℕ) (b : Bool) :
        QuantumTest.Fits (readChallenge lam).inputQubits (toy.indCPALaw lam () b) := by
      rw [challenge_framed_law]
      intro w hw
      rw [PMF.mem_support_pure_iff] at hw
      exact hw ▸ (challenge_fits lam b).le
    exact Filter.Eventually.of_forall fun lam => ⟨fits_bit lam false, fits_bit lam true⟩
  have negligible := secure readChallenge read_challenge_size fits
  have advantage_one (lam : ℕ) :
      (readChallenge lam).advantage
        ((toy.indCPALaw lam () false).map (QuantumTest.padInput (readChallenge lam).inputQubits))
        ((toy.indCPALaw lam () true).map (QuantumTest.padInput (readChallenge lam).inputQubits)) = 1 := by
    simp [QuantumTest.advantage, challenge_framed_law, PMF.pure_map, read_challenge_bit, Game.succProbability]
  simp only [advantage_one] at negligible
  exact not_negligible_const one_ne_zero negligible

theorem toy_supported_key_width : toy.Strict (fun _ => 3) := by
  intro lam depth k hk
  rw [toy_keys, PMF.mem_support_pure_iff] at hk
  subst k
  rfl

theorem toy_compact : toy.Compact (fun _ => 1) := by
  refine ⟨⟨0, Filter.Eventually.of_forall (fun _ => by simp)⟩, ?_⟩
  intro lam depth keys hk word ciphertexts
  change ∀ bit : Bool, [bit ^^ clearOutput (BooleanCircuit.decode word) ciphertexts].length ≤ 1
  intro bit
  simp

section MultiHop

def adaptiveStrategy : QuantumMultiHopStrategy Unit :=
  fun pp lam _ history =>
    if pp = [true] ∧ lam = 3 then
      if history.isEmpty then some (.encrypt true)
      else if h : history.length = 1 then
        some (.evaluate nandCircuit fun _ => ⟨0, by omega⟩)
      else if history.length = 2 ∧ history[1]?.bind Prod.snd = some [true, false] then
        some (.encrypt false)
      else none
    else none

noncomputable def hop (observed : List Bool) (fuel : ℕ) : PMF (Unit × QuantumMultiHopTrace) :=
  runQuantumMultiHop (PMF.pure ()) (fun _ b => PMF.pure [b])
    (fun _ _ operands => PMF.pure (observed, [!(operands == [[true], [true]])]))
    3 [true] adaptiveStrategy fuel

def firstOutput : QuantumMultiHopEntry × Bool := (([true], none), true)

def nandOutput (observed : List Bool) : QuantumMultiHopEntry × Bool :=
  (([false], some observed), false)

def finalOutput : QuantumMultiHopEntry × Bool := (([false], none), false)

/-- One repeated-operand NAND is counted as one Eval request, and its observed record
changes the strategy's next action. -/
theorem adaptive_observes_measurements :
    hop [true, false] 3 =
      PMF.pure ((), ⟨[firstOutput, nandOutput [true, false], finalOutput], 1, true⟩) ∧
    hop [false, true] 3 =
      PMF.pure ((), ⟨[firstOutput, nandOutput [false, true]], 1, true⟩) := by
  constructor <;> simp [hop, runQuantumMultiHop, runQuantumMultiHop.go, adaptiveStrategy,
    PMF.pure_map, firstOutput, nandOutput, finalOutput]
  all_goals rfl

noncomputable def stopRun (fuel : ℕ) : PMF (Unit × QuantumMultiHopTrace) :=
  runQuantumMultiHop (PMF.pure ()) (fun _ b => PMF.pure [b])
    (fun _ _ _ => PMF.pure ([], [false])) 0 [] (fun _ _ _ _ => none) fuel

private theorem stopped_prefix (fuel : ℕ) : stopRun fuel = PMF.pure ((), ⟨[], 0, true⟩) := by
  cases fuel <;> simp [stopRun, runQuantumMultiHop, runQuantumMultiHop.go, PMF.pure_map]

theorem stopping_and_scoring :
    QuantumMultiHopTrace.Stops stopRun ∧ QuantumMultiHopTrace.BoundedEvaluations stopRun 0 ∧
    QuantumMultiHopTrace.errorProbability stopRun (fun _ _ => false) = 0 := by
  simp [QuantumMultiHopTrace.Stops, QuantumMultiHopTrace.BoundedEvaluations,
    QuantumMultiHopTrace.errorProbability, stopped_prefix, PMF.pure_map, Game.succProbability]

theorem wrong_decryption_score :
    QuantumMultiHopTrace.errorProbability
      (fun _ => PMF.pure ((), ⟨[firstOutput], 0, true⟩)) (fun _ _ => false) = 1 := by
  simp [QuantumMultiHopTrace.errorProbability, firstOutput, PMF.pure_map, Game.succProbability]

private theorem toy_hop_encryption (pp : List Bool) (lam : ℕ) (pk : List Bool) (b : Bool) :
    ProbComp.eval (toy.encrypt pp lam pk b) = PMF.pure [b] := by
  simp [toy]

private theorem toy_hop_evaluation (lam : ℕ) (evk : List Bool) (C : BooleanCircuit)
    (ciphertexts : List (List Bool)) :
    toy.runEval lam evk C ciphertexts = PMF.pure ([false], [clearOutput (some C) ciphertexts]) :=
  eval_toy lam evk (some C) ciphertexts

def actualHopStrategy (expected : Bool) : QuantumMultiHopStrategy QuantumKeys :=
  fun pp lam keys history =>
    if pp = two.pp ∧ lam = 3 ∧ keys.publicKey = testKeys.publicKey ∧
        keys.evalKey = testKeys.evalKey ∧ keys.secretKey = testKeys.secretKey then
      if history.isEmpty then some (.encrypt true)
      else if h : history.length = 1 then
        some (.evaluate nandCircuit fun _ => ⟨0, by omega⟩)
      else if h : history.length = 2 ∧ history[1]?.bind Prod.snd = some [expected] then
        some (.evaluate nandCircuit fun _ => ⟨1, by omega⟩)
      else none
    else none

/-- The actual wrapper supplies the toy keys and starts each Eval on fresh qubits.
The second Eval uses the first Eval's ciphertext and runs if its recorded bit is false. -/
theorem actual_toy_multihop :
    quantumMultiHopRun toy 3 (actualHopStrategy false) 3 =
      PMF.pure (testKeys, ⟨[firstOutput, nandOutput [false], (([true], some [false]), true)], 2, true⟩) ∧
    quantumMultiHopRun toy 3 (actualHopStrategy true) 3 =
      PMF.pure (testKeys, ⟨[firstOutput, nandOutput [false]], 1, true⟩) := by
  constructor <;> simp [quantumMultiHopRun, quantumMultiHopRunWithSchedule, runQuantumMultiHop, runQuantumMultiHop.go,
    toy_keys, toy_setup, toy_hop_encryption, toy_hop_evaluation, actualHopStrategy,
    clearOutput, firstOutput, nandOutput, PMF.pure_map]
  all_goals rfl

def toyFalseDecrypt : QuantumFHEScheme :=
  { toy with decrypt := fun _ _ _ _ => false }

private def oneEncryption : QuantumMultiHopStrategy QuantumKeys := fun _ _ _ history =>
  if history.isEmpty then some (.encrypt true) else none

private theorem one_encryption_prefix (lam fuel : ℕ) :
    quantumMultiHopRun toyFalseDecrypt lam oneEncryption fuel =
      PMF.pure (testKeys, if fuel = 0 then ⟨[], 0, false⟩ else ⟨[firstOutput], 0, true⟩) := by
  change quantumMultiHopRun toy lam oneEncryption fuel = _
  rcases fuel with _ | (_ | fuel) <;>
    simp [quantumMultiHopRun, quantumMultiHopRunWithSchedule, runQuantumMultiHop, runQuantumMultiHop.go, toy_keys,
      toy_hop_encryption, oneEncryption, firstOutput, PMF.pure_map]

private theorem one_certain_prefix (experiment : ℕ → Game)
    (h : (experiment 1).succProbability = 1) :
    (⨆ fuel, (experiment fuel).succProbability) = 1 := by
  have bounded : ∀ fuel, (experiment fuel).succProbability ≤ 1 :=
    fun _ => Game.succProbability_le_one _
  refine le_antisymm (ciSup_le bounded) ?_
  rw [← h]
  have upper : BddAbove (Set.range fun fuel => (experiment fuel).succProbability) :=
    ⟨1, by rintro _ ⟨fuel, rfl⟩; exact bounded fuel⟩
  exact le_ciSup upper 1

/-- A strategy that encrypts true once and stops exposes wrong fresh decryption
with certainty, with a zero evaluation budget. -/
theorem toy_wrong_multihop :
    ¬ QuantumMultiHopCorrect toyFalseDecrypt := by
  intro correct
  have stops (lam : ℕ) :
      QuantumMultiHopTrace.Stops (quantumMultiHopRun toyFalseDecrypt lam oneEncryption) := by
    unfold QuantumMultiHopTrace.Stops
    apply one_certain_prefix
    simp [one_encryption_prefix, PMF.pure_map, Game.succProbability]
  have counts (lam : ℕ) :
      QuantumMultiHopTrace.BoundedEvaluations
        (quantumMultiHopRun toyFalseDecrypt lam oneEncryption) 0 := by
    intro fuel result hr
    rw [one_encryption_prefix, PMF.mem_support_pure_iff] at hr
    subst result
    split_ifs <;> exact Nat.le_refl 0
  have wrong (lam : ℕ) :
      QuantumMultiHopTrace.errorProbability (quantumMultiHopRun toyFalseDecrypt lam oneEncryption)
        (fun keys => toyFalseDecrypt.decrypt (toyFalseDecrypt.pp lam) lam keys.secretKey) = 1 := by
    unfold QuantumMultiHopTrace.errorProbability
    apply one_certain_prefix
    rw [one_encryption_prefix]
    simp [PMF.pure_map, Game.succProbability, toyFalseDecrypt, firstOutput]
  have negligible := correct oneEncryption (fun _ => 0) (fun _ => .exact)
    (PolynomiallyBounded.const 0) (fun lam => quantumMultiHopScheduleHasError_exact _ lam _) stops counts
  change Negligible (fun lam => QuantumMultiHopTrace.errorProbability
    (quantumMultiHopRun toyFalseDecrypt lam oneEncryption)
    (fun keys => toyFalseDecrypt.decrypt (toyFalseDecrypt.pp lam) lam keys.secretKey)) at negligible
  simp only [wrong] at negligible
  exact not_negligible_const one_ne_zero negligible

end MultiHop

/-- The identity evaluated on an encryption of true is a counterexample to one-hop
correctness for the wrong decryptor, even with the error-zero schedule. -/
theorem toy_wrong_correct : ¬ QuantumFHEScheme.Correct toyFalseDecrypt := by
  intro correct
  have small : PolynomiallyBounded (fun _ : ℕ => identityCircuit.2.size) :=
    PolynomiallyBounded.const _
  have arity (lam : ℕ) : [true].length = identityCircuit.1 := rfl
  have wrong (lam : ℕ) : (toyFalseDecrypt.correctnessGameWithSchedule lam .exact ()
      identityCircuit [true]).succProbability = 1 := by
    rw [QuantumScheme.correctnessGameWithSchedule, show toyFalseDecrypt.keyLaw lam () = _ from toy_keys lam,
      PMF.pure_bind]
    have hc : ProbComp.eval ([true].mapM (toyFalseDecrypt.encrypt (toyFalseDecrypt.pp lam) lam
        testKeys.publicKey)) = PMF.pure [[true]] := by simp [toyFalseDecrypt, toy]
    rw [hc, PMF.pure_bind]
    dsimp only
    rw [QuantumScheme.runEvalWithSchedule_exact]
    change Game.succProbability ((toy.runEval lam testKeys.evalKey identityCircuit [[true]]).map _) = 1
    rw [toy_hop_evaluation, PMF.pure_map]
    change Game.succProbability (PMF.pure true) = 1
    simp [Game.succProbability]
  have negligible := correct (fun _ => identityCircuit) (fun _ => [true]) (fun _ => .exact)
    small arity (fun lam => toyFalseDecrypt.honestEvalImplementationsHaveError_exact lam _ _ _)
  simp only [wrong] at negligible
  exact not_negligible_const one_ne_zero negligible

/-- For the actual one-qubit toy procedure, the certificate charges a measurement and a
final controller query, and that query returns the encoded output. -/
theorem toy_eval_budget_shape (budget : ℕ)
    (h : toy.EvalWorkBoundOn (fun _ : Unit => {evalInput}) (fun _ _ => budget)) :
    ∃ (description : List Bool) (controller : QuantumControllerInput → Option (List Bool))
      (controlTime : QuantumControllerInput → ℕ),
      2 + 2 * controlTime (description, 1, [false]) ≤ budget ∧
      controller (description, 1, [false]) = some [false, false, false, true] := by
  rcases h with ⟨description, qubits, controller, buildTime, buildSpace, commandTimeBound,
    controlTime, controlSpace, buildMachine, controlMachine, agrees⟩
  obtain ⟨register, cost, commands⟩ := agrees () evalInput rfl
  change qubits evalInput = 1 at register
  change buildTime evalInput + qubits evalInput + 1 + (1 + 1) * commandTimeBound evalInput ≤
    budget at cost
  have measured : (toy.evaluateOn evalInput).program.maxOperations false = 1 := rfl
  rw [measured] at commands
  obtain ⟨queryCost, command⟩ := commands 1 [false] (by decide) (by decide)
  refine ⟨description evalInput, controller, controlTime, ?_, ?_⟩
  · change controlTime (description evalInput, 1, [false]) ≤ commandTimeBound evalInput at queryCost
    omega
  · exact command.trans (by decide)

/-- KeyGen frames its depth according to the scheme. Enc and Dec use distinct key and data fields. -/
theorem classical_machine_input_encoders :
    encQuantumKeyGenInput encUnary (two.pp, 3, 5) =
      encProd encBits (encProd encUnary encUnary) (two.pp, 3, 5) ∧
    encQuantumKeyGenInput (encSubsingleton Unit) (two.pp, 3, ()) =
      encProd encBits (encProd encUnary (encSubsingleton Unit)) (two.pp, 3, ()) ∧
    encQuantumEncInput (two.pp, 3, testKeys.publicKey, true) =
      encProd encBits (encProd encUnary (encProd encBits encBool))
        (two.pp, 3, [true], true) ∧
    encQuantumDecInput (two.pp, 3, testKeys.secretKey, [false, true]) =
      encProd encBits (encProd encUnary (encProd encBits encBits))
        (two.pp, 3, [true, false, true], [false, true]) :=
  ⟨rfl, rfl, rfl, rfl⟩

def levelledToy : QuantumLevelledScheme where
  setup := toy.setup
  keyGen pp lam _ := toy.keyGen pp lam ()
  encrypt := toy.encrypt
  decrypt := toy.decrypt
  evaluate := toy.evaluate

/-- The fully homomorphic certificate supplies the three encoded machine requirements,
procedure-level Eval efficiency and the bit experiment at the unit depth. -/
theorem toy_fhe_certificate_shape (width : ℕ → ℕ) (h : IsQuantumFHE toy width) :
    QuantumFHEScheme.Correct toy ∧ toy.Compact width ∧
    IsPPTOn (encQuantumKeyGenInput (encSubsingleton Unit)) encQuantumKeys toy.keyGenOn ∧
    IsPPTOn encQuantumEncInput encBits toy.encryptOn ∧
    ComputableInPolyTime toy.decryptOn encQuantumDecInput encBool ∧
    toy.EvalEfficient ∧
    QuantumTest.EnsemblesIndistinguishable (fun lam => toy.indCPALaw lam () false)
      (fun lam => toy.indCPALaw lam () true) := by
  obtain ⟨_, keyGen, encrypt, decrypt⟩ := h.classicalEfficient
  exact ⟨h.correct, h.compact, keyGen, encrypt, decrypt, h.evaluateEfficient, h.secure⟩

/-- The levelled certificate supplies unary-depth KeyGen and the bit experiment
at the polynomial depth schedule selected by the caller. -/
theorem toy_levelled_certificate_shape (width depths : ℕ → ℕ) (h : IsQuantumLevelledHE levelledToy width)
    (polyDepth : PolynomiallyBounded depths) :
    QuantumLevelledScheme.Correct levelledToy ∧ levelledToy.Compact width ∧
    IsPPTOn (encQuantumKeyGenInput encUnary) encQuantumKeys levelledToy.keyGenOn ∧
    levelledToy.EvalEfficient ∧
    QuantumTest.EnsemblesIndistinguishable
      (fun lam => levelledToy.indCPALaw lam (depths lam) false)
      (fun lam => levelledToy.indCPALaw lam (depths lam) true) := by
  obtain ⟨_, keyGen, _, _⟩ := h.classicalEfficient
  exact ⟨h.correct, h.compact, keyGen, h.evaluateEfficient, h.secure depths polyDepth⟩

end LevelledHE.Sanity.P2.Scheme

end
