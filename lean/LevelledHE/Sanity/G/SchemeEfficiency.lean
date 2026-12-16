module

public import LevelledHE.Defs.G.SchemeEfficiency
public import LevelledHE.Sanity.G.Scheme

/-! Machine encodings, supported-key domains and the evaluator's charged commands. -/

@[expose] public section

namespace LevelledHE.Sanity.G.SchemeEfficiency

open LevelledHE.G Cslib Cslib.Encoding Cslib.Probability
open LevelledHE.Sanity.G.Scheme (toy toy_key_law measured_returns)
open LevelledHE.Sanity.P2.Scheme (testKeys identityCircuit)
open Turing.MultiTapeTM (encUnary)

def builderInput : QuantumEvalInput :=
  ⟨3, testKeys.evalKey, P2.BooleanCircuit.enc identityCircuit, [[true]]⟩

/-- The raw builder has exactly the public evaluator input fields. -/
theorem builder_encoding :
    encQuantumEvalInput builderInput =
      encProd encUnary (encProd encBits (encProd encBits (encList encBits)))
        (3, testKeys.evalKey, P2.BooleanCircuit.enc identityCircuit, [[true]]) ∧
    encQuantumEvalInput builderInput ≠ encQuantumEvalInput {builderInput with lam := 4} :=
  ⟨rfl, by decide⟩

/-- Raw wrappers still use the same probabilities and the same checked quantum procedure. -/
theorem machine_wrappers :
    ProbComp.eval ((toy Unit).keyGenOn (3, ())) = PMF.pure testKeys ∧
    ProbComp.eval ((toy Unit).encryptOn (3, testKeys.publicKey, true)) = PMF.pure [true] ∧
    (toy Unit).decryptOn (3, testKeys.secretKey, [false, true]) = false ∧
    ((toy Unit).evaluateOn builderInput).runRecorded EvalSchedule.exact = PMF.pure ([false], [true]) := by
  refine ⟨by simp [QuantumScheme.keyGenOn, toy], by simp [QuantumScheme.encryptOn, toy], rfl, ?_⟩
  exact (measured_returns _ _ _).1

/-- Timing domains refer to the key field actually received by each algorithm. A supported
public key is not an evaluation key of the same run. -/
theorem key_domains : (toy Unit).SupportedKey 3 () P2.QuantumKeys.publicKey [true] ∧
    ¬ (toy Unit).SupportedKey 3 () P2.QuantumKeys.evalKey [true] := by
  simp [QuantumScheme.SupportedKey, toy_key_law, testKeys]

/-- The actual one-qubit program is charged for its measurement and final query. The
controller returns the encoded result after that measurement. -/
theorem budget_charges_operation_and_query (budget : ℕ)
    (h : (toy Unit).EvalWorkBoundOn (fun _ : Unit => {builderInput}) (fun _ _ => budget)) :
    ∃ (description : List Bool) (controller : P2.QuantumControllerInput → Option (List Bool))
      (time : P2.QuantumControllerInput → ℕ),
      2 + 2 * time (description, 1, [false]) ≤ budget ∧
      controller (description, 1, [false]) = some [false, false, false, true] := by
  rcases h with ⟨description, qubits, controller, buildTime, buildSpace, commandTimeBound,
    controlTime, controlSpace, buildMachine, controlMachine, agrees⟩
  obtain ⟨_, register, cost, commands⟩ := agrees () builderInput rfl
  change qubits builderInput = 1 at register
  change buildTime builderInput + qubits builderInput + 1 + 2 * commandTimeBound builderInput ≤ budget at cost
  have measured : ((toy Unit).evaluateOn builderInput).procedure.program.maxOperations false = 1 := rfl
  rw [measured] at commands
  obtain ⟨queryCost, command⟩ := commands 1 [false] (by decide) (by decide)
  refine ⟨description builderInput, controller, controlTime, ?_, command.trans rfl⟩
  change controlTime (description builderInput, 1, [false]) ≤ commandTimeBound builderInput at queryCost
  omega

/-- A zero budget is rejected even when the builder and controller themselves are free. -/
theorem zero_builder_budget :
    ¬ (toy Unit).EvalWorkBoundOn (fun _ : Unit => {builderInput}) (fun _ _ => 0) := by
  intro h
  obtain ⟨_, _, _, impossible, _⟩ := budget_charges_operation_and_query 0 h
  omega

/-- The fully homomorphic conditions expose total KeyGen and evaluate under the installed
schedule. The measure on the public view is the same as the one used by the generic model. -/
theorem fhe_certificate (width : ℕ → ℕ) (h : IsQuantumFHE (toy Unit) width) :
    IsPPTOn (encProd encUnary (encSubsingleton Unit)) P2.encQuantumKeys (toy Unit).keyGenOn ∧
      (toy Unit).EvalEfficient ∧ QuantumFHEScheme.Correct (toy Unit) ∧
      (toy Unit).INDCPA (fun _ => ()) :=
  ⟨h.classicalEfficient.1, h.evaluateEfficient, h.correct, h.secure⟩

/-- The levelled conditions use a unary depth and expose security at any polynomial schedule. -/
theorem levelled_certificate (width depths : ℕ → ℕ) (h : IsQuantumLevelledHE (toy ℕ) width)
    (polyDepth : PolynomiallyBounded depths) :
    IsPPTOn (encProd encUnary encUnary) P2.encQuantumKeys (toy ℕ).keyGenOn ∧
      (toy ℕ).EvalEfficient ∧ QuantumLevelledScheme.Correct (toy ℕ) ∧ (toy ℕ).INDCPA depths :=
  ⟨h.classicalEfficient.1, h.evaluateEfficient, h.correct, h.secure depths polyDepth⟩

end LevelledHE.Sanity.G.SchemeEfficiency
