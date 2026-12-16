module

public import LevelledHE.Defs.G.Scheme
public import LevelledHE.Sanity.G.Procedures
public import LevelledHE.Sanity.P2.Scheme
public import CslibFrontier.Crypto.Negligible.Basic

/-! The public entry point, fixed schedules and correctness experiment on a measured toy Eval. -/

@[expose] public section

namespace LevelledHE.Sanity.G.Scheme

open LevelledHE.G Cslib Cslib.Probability Cslib.Crypto Cslib.Encoding
open LevelledHE.Sanity.G.Action (two)
open LevelledHE.Sanity.G.Procedures (after_single emptyWires tapeSchedule)
open LevelledHE.Sanity.P2.Scheme (identityCircuit clearOutput testKeys)
open LevelledHE.Sanity.P2.Quantum (measure_basis)
open scoped NNReal

/-- The toy procedure measures a fresh qubit and XORs it into the computed answer. -/
def measuredEval (C : Option P2.BooleanCircuit) (words : List (List Bool)) :
    EvalProcedure (List Bool) :=
  ⟨0, 0, [], none, ⟨1, .measure 0 fun b => .done [b ^^ clearOutput C words]⟩⟩

/-- One setup-free syntax serves the toy levelled or fully homomorphic experiment. -/
def toy (Depth : Type) : QuantumScheme Depth where
  keyGen _ _ := pure testKeys
  encrypt _ _ b := pure [b]
  decrypt _ _ word := word.headD false
  evaluate _ _ := measuredEval
  implementation _ := EvalSchedule.exact

def wrongDec : QuantumFHEScheme := { toy Unit with decrypt := fun _ _ _ => false }

/-- The raw metadata has no effect on the builder. It supplies the ideal gate only at the
correct point width. -/
theorem attach_semantics (F : ActionFamily) (h : F.ValidDescription two) :
    (EvalProcedure.ofRaw F 2 2 two.pp ⟨0, .done ()⟩).semantic.isSome ∧
    (EvalProcedure.ofRaw F 2 1 two.pp ⟨0, .done ()⟩).semantic.isNone ∧
    (EvalProcedure.ofRaw F 2 2 two.pp ⟨0, .done ()⟩).idealGate = two.coherentGate ∧
    (EvalProcedure.done ()).idealGate = 1 := by
  unfold ActionFamily.ValidDescription at h
  simp [EvalProcedure.ofRaw, EvalProcedure.idealGate, EvalProcedure.done, h]
  rfl

/-- The installed schedule reads the tape width from the public word's header. -/
theorem schedule_header (F : ActionFamily) (header : F.inspect two.pp = some ⟨2, 2, [false, true], 3⟩) :
    EvalSchedule.ofCoh F 2 2 two.pp = FixedSchedule.ofCoh F 2 2 two.pp 3 ∧
    EvalSchedule.exact 2 2 two.pp = .exact := by
  simp [EvalSchedule.ofCoh, EvalSchedule.exact, header]

/-- Either record projection sees the one computational-basis outcome. -/
theorem measured_returns (C : Option P2.BooleanCircuit) (words : List (List Bool))
    (schedule : EvalSchedule) :
    (measuredEval C words).runRecorded schedule = PMF.pure ([false], [clearOutput C words]) ∧
    (measuredEval C words).runController schedule = PMF.pure ([false], [clearOutput C words]) := by
  unfold EvalProcedure.runRecorded EvalProcedure.runController EvalProcedure.run measuredEval
  simp only [Program.runJointFrom, P2.Procedure.initialState]
  rw [measure_basis]
  simp

/-- The raw entry point decodes a valid word and sends a word with trailing bits to fallback. -/
theorem raw_entry :
    EvalProcedure.runRecorded
      ((toy ℕ).evaluateRaw 3 testKeys.evalKey (P2.BooleanCircuit.enc identityCircuit) [[true]])
      EvalSchedule.exact = PMF.pure ([false], [true]) := by
  rw [QuantumScheme.evaluateRaw]
  exact (measured_returns (P2.BooleanCircuit.decode (P2.BooleanCircuit.enc identityCircuit))
    [[true]] EvalSchedule.exact).1

theorem malformed_raw_entry :
    EvalProcedure.runRecorded
      ((toy ℕ).evaluateRaw 3 testKeys.evalKey (P2.BooleanCircuit.enc identityCircuit ++ [true]) [[true]])
      EvalSchedule.exact = PMF.pure ([false], [false]) := by
  rw [QuantumScheme.evaluateRaw]
  exact (measured_returns (P2.BooleanCircuit.decode (P2.BooleanCircuit.enc identityCircuit ++ [true]))
    [[true]] EvalSchedule.exact).1

/-- Key generation and public experiments have no extra setup input. -/
theorem toy_key_law (Depth : Type) (lam : ℕ) (depth : Depth) :
    (toy Depth).keyLaw lam depth = PMF.pure testKeys := by simp [QuantumScheme.keyLaw, toy]

theorem public_words :
    (toy Unit).indCPALaw 3 () true = PMF.pure
      (encProd encBits (encProd encBits encBits) (testKeys.publicKey, testKeys.evalKey, [true])) ∧
    (toy Unit).indCPALaw 3 () false ≠ (toy Unit).indCPALaw 3 () true := by
  simp only [QuantumScheme.indCPALaw, toy_key_law, _root_.PMF.pure_bind]
  constructor <;> simp [toy, quantumINDCPAWord, testKeys]
  intro same
  simpa using congrArg (fun law : PMF (List Bool) => law.support) same

/-- Running the installed schedule still exposes the ordinary measurement outcome. -/
theorem toy_eval (lam : ℕ) (evk : List Bool) (C : P2.BooleanCircuit) (words : List (List Bool))
    (schedule : EvalSchedule) :
    (toy Unit).runEvalWithSchedule lam schedule evk C words =
      PMF.pure ([false], [clearOutput (some C) words]) ∧
    (toy Unit).runEval lam evk C words = PMF.pure ([false], [clearOutput (some C) words]) := by
  exact ⟨(measured_returns _ _ _).1, (measured_returns _ _ _).1⟩

private def tapeProbe : EvalProcedure (List Bool) :=
  ⟨0, 0, [], none, ⟨0, .primitive .action emptyWires (fun _ => .done [true])⟩⟩

private def tapedToy : QuantumFHEScheme :=
  { toy Unit with
    evaluate := fun _ _ _ _ => tapeProbe
    implementation := fun _ _ _ _ =>
      .taped 1 fun _ => (ReversibleCircuit.mk 0 []).implementation (by simp [ReversibleCircuit.WellFormed]) }

/-- The installed tape is visible to a caller of Eval, while the controller sees an empty
measurement history on this procedure. -/
private theorem installed_tape_record :
    ([true], [true]) ∈ (tapedToy.runEval 3 testKeys.evalKey identityCircuit [[false]]).support ∧
    ([true], [true]) ∉ (tapeProbe.runController (tapedToy.implementation 3)).support := by
  let initial : P2.Density (P2.QWord 0) := tapeProbe.procedure.initialState
  let joint := Program.runJointFrom (1 : Cslib.Quantum.Gate 0) tapeSchedule
    (.primitive .action emptyWires fun _ => .done [true]) initial [] []
  change ([true], [true]) ∈ (joint.map fun (_, record, output, _) => (record, output)).support ∧
    ([true], [true]) ∉ (joint.map fun (history, _, output, _) => (history, output)).support
  constructor
  · obtain ⟨post, supported⟩ := after_single true initial
    rw [PMF.mem_support_map_iff]
    refine ⟨([], [true], [true], post), ?_, rfl⟩
    unfold joint
    rw [Program.runJointFrom.eq_def, PMF.mem_support_bind_iff]
    refine ⟨([true], post), supported, ?_⟩
    change ([], [true], [true], post) ∈ (PMF.pure ([], [true], [true], post)).support
    simp
  · rw [PMF.mem_support_map_iff]
    rintro ⟨result, supported, heq⟩
    unfold joint at supported
    rw [Program.runJointFrom.eq_def, PMF.mem_support_bind_iff] at supported
    obtain ⟨⟨record, post⟩, _, reached⟩ := supported
    change result ∈ (PMF.pure ([], record, [true], post)).support at reached
    rw [PMF.mem_support_pure_iff] at reached
    rw [reached] at heq
    simp at heq

/-- The exact schedule qualifies for every honest execution of the toy. -/
theorem toy_precision (lam : ℕ) (bits : List Bool) (C : P2.BooleanCircuit) (s : EvalSchedule) :
    (toy Unit).HonestEvalImplementationsHaveError lam s () C bits := by
  intro keys hk c hc
  exact Or.inl rfl

private theorem bit_ciphertexts (lam : ℕ) (key : List Bool) (bits : List Bool) :
    ProbComp.eval (bits.mapM ((toy Unit).encrypt lam key)) = PMF.pure (bits.map fun b => [b]) := by
  simp [toy]

private theorem toy_game (lam : ℕ) (C : P2.BooleanCircuit) (bits : List Bool) (s : EvalSchedule) :
    (toy Unit).correctnessGameWithSchedule lam s () C bits = PMF.pure false := by
  rw [QuantumScheme.correctnessGameWithSchedule, toy_key_law, PMF.pure_bind, bit_ciphertexts,
    PMF.pure_bind, (toy_eval _ _ _ _ _).1, PMF.pure_map]
  have inputs :
      (fun i : Fin C.1 => ((bits.map fun b => [b])[i.val]?.getD []).headD false) =
        (fun i : Fin C.1 => bits[i.val]?.getD false) := by
    funext i
    rw [List.getElem?_map]
    cases bits[i.val]? <;> rfl
  change PMF.pure ((C.eval (fun i => ((bits.map fun b => [b])[i.val]?.getD []).headD false)) !=
    C.eval (fun i => bits[i.val]?.getD false)) = PMF.pure false
  rw [inputs]
  simp

/-- On one encryption of true, correct and constantly wrong decryption have opposite scores. -/
theorem correctness_control :
    (toy Unit).correctnessGameWithSchedule 3 EvalSchedule.exact () identityCircuit [true] = PMF.pure false ∧
    wrongDec.correctnessGameWithSchedule 3 EvalSchedule.exact () identityCircuit [true] = PMF.pure true := by
  refine ⟨toy_game _ _ _ _, ?_⟩
  unfold QuantumScheme.correctnessGameWithSchedule
  change ((toy Unit).keyLaw 3 ()).bind _ = _
  rw [toy_key_law, PMF.pure_bind]
  change (ProbComp.eval ([true].mapM ((toy Unit).encrypt 3 testKeys.publicKey))).bind _ = _
  rw [bit_ciphertexts, PMF.pure_bind]
  change ((toy Unit).runEvalWithSchedule 3 EvalSchedule.exact testKeys.evalKey identityCircuit [[true]]).map _ = _
  rw [(toy_eval _ _ _ _ _).1, PMF.pure_map]
  rfl

/-- The actual one-bit correctness bound is negligible for every circuit family and schedule. -/
theorem fhe_correct : QuantumFHEScheme.Correct (toy Unit) := by
  intro circuits bits schedule _ _ _
  simp [toy_game, Game.succProbability]

/-- Every output has one bit and the secret width is strict at three bits. Zero output width
and a wrongly shortened secret width fail on the same supported key. -/
theorem width_controls : (toy Unit).Compact (fun _ => 1) ∧
    ¬ (toy Unit).Compact (fun _ => 0) ∧ (toy ℕ).Strict (fun _ => 3) ∧
    ¬ (toy ℕ).Strict (fun _ => 2) := by
  refine ⟨⟨PolynomiallyBounded.const 1, ?_⟩, ?_, ?_, ?_⟩
  · intro lam depth keys key word words bit
    exact le_rfl
  · intro compact
    have h := compact.2 3 () testKeys (by simp [toy_key_law]) [] []
    exact (by decide : ¬ (1 : ℕ) ≤ 0) (h false)
  · intro lam depth keys hk
    rw [toy_key_law, PMF.mem_support_pure_iff] at hk
    subst keys
    rfl
  · intro strict
    exact (by decide : (3 : ℕ) ≠ 2) (strict 3 0 testKeys (by simp [toy_key_law]))

end LevelledHE.Sanity.G.Scheme
