module

public import LevelledHE.Defs.P2.ClosedEval
public import LevelledHE.Defs.P2.MultiHop

/-!
# The closed quantum-evaluated scheme

Paper-v2 p2_cycle.tex at f625dadd, `cons:p2-closed` and `lem:p2-multihop`.
The scheme exposes the three serialized keys. The multi-hop experiment retains the sampled
closed key to score good ciphertexts while the strategy sees the serialized keys and the
entire measurement record from every evaluation. One fixed schedule is shared across requests
(L41).
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- The key words produced by the two branches of KeyGen. -/
def closedKeyWords {p : Params} : Option (ClosedKey p) → QuantumKeys
  | none => ⟨[], [], []⟩
  | some key => ⟨key.publicWord, key.evalWord, key.secretWord⟩

/-- Published KeyGen forgets the private witnesses used to state the good-key law. -/
noncomputable def closedKeyGen (M : ActMachine) (p : Params) (pp : List Bool) :
    ProbComp QuantumKeys :=
  closedKeyWords <$> closedKeyGenWitness M p pp

/-- The FHE scheme of `cons:p2-closed`. Its setup fixes the public group action at the bit
length of the parameters. All four algorithms receive the supplied description word and
branch on the parameter tests. -/
noncomputable def closedScheme (F : ActionFamily) (δ α : ℚ) : QuantumFHEScheme where
  setup lam :=
    let p := params δ α lam
    ⟨p.kappa, F.description p.kappa p.kappa_pos⟩
  keyGen pp lam _ := closedKeyGen F.actMachine (params δ α lam) pp
  encrypt pp lam pk bit := closedEnc F.actMachine (params δ α lam) pp pk bit
  decrypt pp lam sk ciphertext := closedDec F.actMachine (params δ α lam) pp sk ciphertext
  evaluate pp lam evk circuit ciphertexts :=
    let p := params δ α lam
    closedEval p (F.description p.kappa p.kappa_pos).pointBits pp evk circuit ciphertexts

/-- Exact width of a delivered ciphertext at the parameters, on either branch. -/
def closedEvalWidth (p : Params) : ℕ :=
  if SetupTests p then 1 + p.nu * laneWidth p else 1

/-- The shared error unit `2^(-v²)` for closed good keys and correctness. -/
noncomputable def closedError (p : Params) : ℝ≥0 := 1 / (2 : ℝ≥0) ^ (p.v ^ 2)

/-- The probability of a property under a computation's law. -/
noncomputable def closedEventProbability {X : Type} (law : PMF X) (event : X → Prop) : ℝ≥0 := by
  classical
  exact Game.succProbability (law.map fun x => decide (event x))

/-- The full record and ciphertext from one evaluation under the supplied fixed schedule (L41). -/
noncomputable def closedEvalLaw (F : ActionFamily) {p : Params}
    (key : ClosedKey p) (C : BooleanCircuit) (ciphertexts : List (List Bool))
    (schedule : (closedScheme F p.δ p.α).Schedule p.lam) :
    PMF (List Bool × List Bool) :=
  (closedScheme F p.δ p.α).runEvalWithSchedule p.lam schedule key.evalWord C ciphertexts

/-- Give the strategy the serialized keys from the sampled witness. -/
def closedMultiHopWitnessStrategy {p : Params} (strategy : QuantumMultiHopStrategy QuantumKeys) :
    QuantumMultiHopStrategy (Option (ClosedKey p)) :=
  fun pp lam witness history => strategy pp lam (closedKeyWords witness) history

/-- The adaptive closed experiment shares one fixed schedule across all evaluations (L41) and
retains the key-generation witness for scoring. The strategy receives the three key words and
every measurement outcome, including internal outcomes of implementation circuits (L39). -/
noncomputable def closedMultiHopRunWithSchedule (F : ActionFamily) (p : Params)
    (schedule : (closedScheme F p.δ p.α).Schedule p.lam)
    (strategy : QuantumMultiHopStrategy QuantumKeys) (fuel : ℕ) :
    PMF (Option (ClosedKey p) × QuantumMultiHopTrace) :=
  let E := closedScheme F p.δ p.α
  let D := F.description p.kappa p.kappa_pos
  runQuantumMultiHop
    (ProbComp.eval (closedKeyGenWitness F.actMachine p D.pp))
    (fun witness bit => ProbComp.eval (E.encrypt D.pp p.lam (closedKeyWords witness).publicKey bit))
    (fun witness C operands =>
      E.runEvalWithSchedule p.lam schedule (closedKeyWords witness).evalKey C operands)
    p.lam D.pp (closedMultiHopWitnessStrategy strategy) fuel

/-- The adaptive closed experiment with the exact schedule. -/
noncomputable def closedMultiHopRun (F : ActionFamily) (p : Params)
    (strategy : QuantumMultiHopStrategy QuantumKeys) (fuel : ℕ) :
    PMF (Option (ClosedKey p) × QuantumMultiHopTrace) :=
  closedMultiHopRunWithSchedule F p .exact strategy fuel

/-- The fixed schedule meets the paper's per-call precision for every Eval requested at a
supported prefix. -/
def closedMultiHopScheduleHasError (F : ActionFamily) (p : Params)
    (schedule : (closedScheme F p.δ p.α).Schedule p.lam)
    (strategy : QuantumMultiHopStrategy QuantumKeys) : Prop :=
  let E := closedScheme F p.δ p.α
  let D := F.description p.kappa p.kappa_pos
  QuantumMultiHopTrace.EvalRequestsSatisfy (closedMultiHopRunWithSchedule F p schedule strategy)
    p.lam D.pp (closedMultiHopWitnessStrategy strategy) fun witness C operands =>
      let evk := (closedKeyWords witness).evalKey
      let proc := E.evaluate D.pp p.lam evk (some C) operands
      proc.program.ImplementationsHaveError D schedule.toImplementationSchedule
        p.implementationError 0 []

theorem closedMultiHopScheduleHasError_exact (F : ActionFamily) (p : Params)
    (strategy : QuantumMultiHopStrategy QuantumKeys) :
    closedMultiHopScheduleHasError F p .exact strategy := by
  intro fuel result supported
  dsimp only
  cases closedMultiHopWitnessStrategy strategy (F.description p.kappa p.kappa_pos).pp
      p.lam result.1 (result.2.outputs.map Prod.fst) with
  | none => trivial
  | some request =>
      cases request with
      | encrypt _ => trivial
      | evaluate _ _ => exact QuantumScheme.evalImplementationError_nonneg p.lam

/-- The bad event scores the sampled key and every produced ciphertext occurrence, including
fresh encryptions, against the value of that occurrence. -/
def closedMultiHopBad (F : ActionFamily) {p : Params}
    (result : Option (ClosedKey p) × QuantumMultiHopTrace) : Prop :=
  match result.1 with
  | none => True
  | some key => ¬ key.Good F ∨
    ∃ output ∈ result.2.outputs, ¬ key.GoodCiphertext F output.1.1 output.2

/-- The probability that some prefix under the fixed schedule exhibits the bad event. For an
almost surely stopping strategy this gives the event for the complete transcript. -/
noncomputable def closedMultiHopBadProbability (F : ActionFamily) (p : Params)
    (strategy : QuantumMultiHopStrategy QuantumKeys)
    (schedule : (closedScheme F p.δ p.α).Schedule p.lam) : ℝ≥0 :=
  ⨆ fuel,
    closedEventProbability (closedMultiHopRunWithSchedule F p schedule strategy fuel) (closedMultiHopBad F)

end LevelledHE.P2

end
