module

public import LevelledHE.Defs.FHE
public import LevelledHE.Defs.P2.SchemeEfficiency

/-!
# Adaptive multi-hop correctness with measurement outcomes

Paper-v2 prelims.tex at f625dadd, `def:qfhe` and `def:multihop`. The experiment follows the
finite-prefix construction of Part I. An Eval request starts with fresh qubits and its
measurement outcomes, including those inside the implementation circuits, are given to the
strategy together with the resulting ciphertext (L39).
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- One visible produced occurrence. Encryption has no measurement record. -/
abbrev QuantumMultiHopEntry := List Bool × Option (List Bool)

/-- The strategy receives the public description, security parameter, all keys and the visible
produced occurrences. Operand indices may repeat and refer to occurrences, as in Part I. -/
abbrev QuantumMultiHopStrategy (Keys : Type) :=
  List Bool → ℕ → Keys → (history : List QuantumMultiHopEntry) →
    Option (LevelledHE.MultiHopRequest (fun m => Cslib.Circuits.Circuit LevelledHE.nandSignature m 1)
      history.length)

/-- A finite prefix, with each ciphertext's scoring bit in addition to its visible entry. -/
structure QuantumMultiHopTrace where
  outputs : List (QuantumMultiHopEntry × Bool)
  evaluations : ℕ
  stopped : Bool

/-- Run the first `fuel` requests or stop earlier if the strategy stops. Each Eval law is run
on its supplied inputs afresh, returning both the outcome record and the ciphertext. -/
noncomputable def runQuantumMultiHop {Keys : Type}
    (keyGen : PMF Keys) (encrypt : Keys → Bool → PMF (List Bool))
    (evaluate : Keys → BooleanCircuit → List (List Bool) → PMF (List Bool × List Bool))
    (lam : ℕ) (pp : List Bool) (strategy : QuantumMultiHopStrategy Keys) (fuel : ℕ) :
    PMF (Keys × QuantumMultiHopTrace) :=
  keyGen.bind fun keys => (go keys fuel ⟨[], 0, false⟩).map fun trace => (keys, trace)
where
  go (keys : Keys) : ℕ → QuantumMultiHopTrace → PMF QuantumMultiHopTrace
    | 0, trace =>
        PMF.pure { trace with stopped := (strategy pp lam keys (trace.outputs.map Prod.fst)).isNone }
    | fuel + 1, trace =>
        let history := trace.outputs.map Prod.fst
        match strategy pp lam keys history with
        | none => PMF.pure { trace with stopped := true }
        | some (.encrypt bit) =>
            (encrypt keys bit).bind fun c =>
              go keys fuel { trace with outputs := trace.outputs ++ [((c, none), bit)] }
        | some (.evaluate (arity := arity) circuit operands) =>
            let operand (i : Fin arity) := trace.outputs[(operands i).val]'(by
              simpa [history] using (operands i).isLt)
            let C : BooleanCircuit := ⟨arity, circuit⟩
            (evaluate keys C (List.ofFn fun i => (operand i).1.1)).bind fun (measured, c) =>
              go keys fuel
                { trace with
                    outputs := trace.outputs ++ [((c, some measured), C.eval fun i => (operand i).2)]
                    evaluations := trace.evaluations + 1 }

namespace QuantumMultiHopTrace

/-- Almost-sure stopping (L28), as the increasing union of the finite-prefix stopping events. -/
def Stops {Keys : Type} (run : ℕ → PMF (Keys × QuantumMultiHopTrace)) : Prop :=
  (⨆ fuel, Game.succProbability ((run fuel).map fun result => result.2.stopped)) = 1

/-- Each supported finite prefix has at most the indicated number of Eval requests. -/
def BoundedEvaluations {Keys : Type} (run : ℕ → PMF (Keys × QuantumMultiHopTrace)) (q : ℕ) : Prop :=
  ∀ fuel result, result ∈ (run fuel).support → result.2.evaluations ≤ q

/-- At every supported prefix, an Eval request selected by the strategy satisfies the given
property of the keys, circuit and operands. -/
def EvalRequestsSatisfy {Keys : Type} (run : ℕ → PMF (Keys × QuantumMultiHopTrace))
    (lam : ℕ) (pp : List Bool) (strategy : QuantumMultiHopStrategy Keys)
    (property : Keys → BooleanCircuit → List (List Bool) → Prop) : Prop :=
  ∀ fuel result, result ∈ (run fuel).support →
    let history := result.2.outputs.map Prod.fst
    match strategy pp lam result.1 history with
    | some (.evaluate circuit operands) =>
        property result.1 ⟨_, circuit⟩ (List.ofFn fun i => (history.get (operands i)).1)
    | _ => True

/-- Probability of any wrong decryption, as the supremum of the wrong-decryption events of
the finite prefixes. Decryption is deterministic. -/
noncomputable def errorProbability {Keys : Type} (run : ℕ → PMF (Keys × QuantumMultiHopTrace))
    (decrypt : Keys → List Bool → Bool) : ℝ≥0 :=
  ⨆ fuel, Game.succProbability ((run fuel).map fun (keys, trace) =>
    trace.outputs.any fun ((c, _), bit) => decrypt keys c != bit)

end QuantumMultiHopTrace

/-- The adaptive experiment uses the same fixed schedule for each fresh Eval and exposes its
full measurement record. -/
noncomputable def quantumMultiHopRunWithSchedule (E : QuantumFHEScheme) (lam : ℕ)
    (schedule : E.Schedule lam)
    (strategy : QuantumMultiHopStrategy QuantumKeys) (fuel : ℕ) : PMF (QuantumKeys × QuantumMultiHopTrace) :=
  runQuantumMultiHop (E.keyLaw lam ()) (fun keys b =>
    ProbComp.eval (E.encrypt (E.pp lam) lam keys.publicKey b))
    (fun keys C operands => E.runEvalWithSchedule lam schedule keys.evalKey C operands)
    lam (E.pp lam) strategy fuel

/-- The adaptive experiment with the exact schedule. -/
noncomputable def quantumMultiHopRun (E : QuantumFHEScheme) (lam : ℕ)
    (strategy : QuantumMultiHopStrategy QuantumKeys) (fuel : ℕ) : PMF (QuantumKeys × QuantumMultiHopTrace) :=
  quantumMultiHopRunWithSchedule E lam .exact strategy fuel

/-- The fixed schedule meets the paper's precision on the calls of each Eval requested in the
adaptive experiment. -/
def quantumMultiHopScheduleHasError (E : QuantumFHEScheme) (lam : ℕ) (schedule : E.Schedule lam)
    (strategy : QuantumMultiHopStrategy QuantumKeys) : Prop :=
  QuantumMultiHopTrace.EvalRequestsSatisfy (quantumMultiHopRunWithSchedule E lam schedule strategy)
    lam (E.pp lam) strategy fun keys C operands =>
      (E.evaluate (E.pp lam) lam keys.evalKey (some C) operands).program.ImplementationsHaveError
        (E.setup lam).2 schedule.toImplementationSchedule (QuantumScheme.evalImplementationError lam) 0 []

theorem quantumMultiHopScheduleHasError_exact (E : QuantumFHEScheme) (lam : ℕ)
    (strategy : QuantumMultiHopStrategy QuantumKeys) :
    quantumMultiHopScheduleHasError E lam .exact strategy := by
  intro fuel result supported
  dsimp only
  cases strategy (E.pp lam) lam result.1 (result.2.outputs.map Prod.fst) with
  | none => trivial
  | some request =>
      cases request with
      | encrypt _ => trivial
      | evaluate _ _ => exact QuantumScheme.evalImplementationError_nonneg lam

/-- The multi-hop condition of `def:qfhe` under every fixed schedule (L41) meeting the paper's
per-call precision (L38). There is no fixed bound on encryption requests or on the strategy's
running time. -/
def QuantumMultiHopCorrect (E : QuantumFHEScheme) : Prop :=
  ∀ (strategy : QuantumMultiHopStrategy QuantumKeys) (q : ℕ → ℕ)
    (schedule : (lam : ℕ) → E.Schedule lam),
    PolynomiallyBounded q →
    (∀ lam, quantumMultiHopScheduleHasError E lam (schedule lam) strategy) →
    (∀ lam, QuantumMultiHopTrace.Stops (quantumMultiHopRunWithSchedule E lam (schedule lam) strategy)) →
    (∀ lam, QuantumMultiHopTrace.BoundedEvaluations
      (quantumMultiHopRunWithSchedule E lam (schedule lam) strategy) (q lam)) →
    Negligible fun lam => QuantumMultiHopTrace.errorProbability
      (quantumMultiHopRunWithSchedule E lam (schedule lam) strategy)
      (fun keys => E.decrypt (E.pp lam) lam keys.secretKey)

end LevelledHE.P2
