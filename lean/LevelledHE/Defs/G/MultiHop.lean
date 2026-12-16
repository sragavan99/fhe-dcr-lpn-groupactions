module

public import LevelledHE.Defs.G.SchemeEfficiency
public import LevelledHE.Defs.P2.MultiHop

/-! # Adaptive quantum multi-hop correctness without a setup argument -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Crypto Cslib.Probability
open P2 (QuantumMultiHopEntry QuantumMultiHopTrace QuantumKeys)

/-- A strategy sees the security parameter, all keys, and the ciphertext occurrences together
with the full records of earlier evaluations. It chooses operands by index with repetitions. -/
abbrev QuantumMultiHopStrategy (Keys : Type) :=
  ℕ → Keys → (history : List QuantumMultiHopEntry) →
    Option (MultiHopRequest (fun m => Cslib.Circuits.Circuit nandSignature m 1) history.length)

/-- A finite prefix of the multi-hop experiment. The same fixed schedule applies to every
request. Eval is run afresh and returns its complete measurement record. -/
noncomputable def quantumMultiHopRunWithSchedule (E : QuantumFHEScheme) (lam : ℕ)
    (schedule : EvalSchedule) (strategy : QuantumMultiHopStrategy QuantumKeys) (fuel : ℕ) :
    PMF (QuantumKeys × QuantumMultiHopTrace) :=
  P2.runQuantumMultiHop (E.keyLaw lam ()) (fun keys bit =>
    ProbComp.eval (E.encrypt lam keys.publicKey bit))
    (fun keys C operands => E.runEvalWithSchedule lam schedule keys.evalKey C operands)
    lam [] (fun _ => strategy) fuel

/-- Finite prefixes with the installed evaluator. -/
noncomputable def quantumMultiHopRun (E : QuantumFHEScheme) (lam : ℕ)
    (strategy : QuantumMultiHopStrategy QuantumKeys) (fuel : ℕ) : PMF (QuantumKeys × QuantumMultiHopTrace) :=
  quantumMultiHopRunWithSchedule E lam (E.implementation lam) strategy fuel

/-- The fixed schedule meets the action precision on each Eval request selected on a supported
history of the experiment. -/
def quantumMultiHopScheduleHasError (E : QuantumFHEScheme) (lam : ℕ) (schedule : EvalSchedule)
    (strategy : QuantumMultiHopStrategy QuantumKeys) : Prop :=
  QuantumMultiHopTrace.EvalRequestsSatisfy (quantumMultiHopRunWithSchedule E lam schedule strategy)
    lam [] (fun _ => strategy) fun keys C operands =>
      (E.evaluate lam keys.evalKey (some C) operands).ScheduleHasError schedule

/-- Multi-hop correctness of `def:qfhe`, paper-v3 prelims.tex at 42f397fa. The strategy
stops almost surely (L28), sees every evaluation measurement (L39), and may request any
number of encryptions. Only the number of evaluations is polynomially bounded. -/
def QuantumMultiHopCorrect (E : QuantumFHEScheme) : Prop :=
  ∀ (strategy : QuantumMultiHopStrategy QuantumKeys) (q : ℕ → ℕ) (schedule : ℕ → EvalSchedule),
    PolynomiallyBounded q →
    (∀ lam, quantumMultiHopScheduleHasError E lam (schedule lam) strategy) →
    (∀ lam, QuantumMultiHopTrace.Stops
      (quantumMultiHopRunWithSchedule E lam (schedule lam) strategy)) →
    (∀ lam, QuantumMultiHopTrace.BoundedEvaluations
      (quantumMultiHopRunWithSchedule E lam (schedule lam) strategy) (q lam)) →
    Negligible fun lam => QuantumMultiHopTrace.errorProbability
      (quantumMultiHopRunWithSchedule E lam (schedule lam) strategy)
      (fun keys => E.decrypt lam keys.secretKey)

end LevelledHE.G
