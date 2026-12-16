module

public import LevelledHE.Defs.G.Procedures
public import LevelledHE.Defs.P2.Scheme

/-! # Classical-key schemes with quantum evaluation and internally sampled descriptions -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Crypto Cslib.Encoding Cslib.Probability Cslib.Quantum
open P2 (BooleanCircuit QuantumKeys QuantumTest QWord Density)
open scoped NNReal

/-- A fixed schedule chooses an implementation from the public description and register layout.
The chosen action circuit or generator is used for all calls with that description. -/
abbrev EvalSchedule := (b width : ℕ) → List Bool → FixedSchedule b width

namespace EvalSchedule

/-- The ideal action at every description. -/
def exact : EvalSchedule := fun _ _ _ => .exact

/-- The actual evaluator's generator. The tape width is read from the raw description. -/
def ofCoh (F : ActionFamily) : EvalSchedule := fun b width pp =>
  FixedSchedule.ofCoh F b width pp (((F.inspect pp).map DescriptionHeader.tapeBits).getD 0)

end EvalSchedule

/-- A procedure built from Eval's raw input. The widths and public word determine the
implemented operation. The optional semantic action specifies its exact behavior on the
subspace of a valid description. It does not enter the raw controller or tape generator. -/
structure EvalProcedure (α : Type) where
  b : ℕ
  width : ℕ
  pp : List Bool
  semantic : Option {D : GroupAction b // D.pointBits = width}
  procedure : P2.Procedure b width α

namespace EvalProcedure

variable {α : Type}

/-- Package a raw builder and attach the semantic description at a matching register width. -/
noncomputable def ofRaw (F : ActionFamily) (b width : ℕ) (pp : List Bool)
    (proc : P2.Procedure b width α) : EvalProcedure α :=
  ⟨b, width, pp,
    (F.description b pp).bind fun D => if h : D.pointBits = width then some ⟨D, h⟩ else none,
    proc⟩

/-- An unconditional classical result, including the scheme's format fallback. -/
def done (a : α) : EvalProcedure α := ⟨0, 0, [], none, ⟨0, .done a⟩⟩

/-- The exact full-register action. Unsupported raw descriptions are assigned the identity
in the ideal interpretation, while the implemented schedule uses the raw public fields. -/
noncomputable def idealGate (proc : EvalProcedure α) : Gate (proc.b + proc.width + proc.width) :=
  match proc.semantic with
  | some ⟨D, h⟩ => h ▸ D.coherentGate
  | none => 1

/-- Joint execution starting with fresh qubits. -/
noncomputable def run (proc : EvalProcedure α) (schedule : EvalSchedule) :
    PMF (List Bool × List Bool × α × Density (QWord proc.procedure.qubits)) :=
  Program.runJointFrom proc.idealGate (schedule proc.b proc.width proc.pp)
    proc.procedure.program proc.procedure.initialState [] []

/-- Project the record exposed to the procedure's controller. -/
noncomputable def runController (proc : EvalProcedure α) (schedule : EvalSchedule) :
    PMF (List Bool × α) :=
  (proc.run schedule).map fun (history, _, output, _) => (history, output)

/-- Project the full chronological record, including the implementation measurements. -/
noncomputable def runRecorded (proc : EvalProcedure α) (schedule : EvalSchedule) :
    PMF (List Bool × α) :=
  (proc.run schedule).map fun (_, record, output, _) => (record, output)

/-- Every action call has the prescribed precision on the valid subspace. A procedure with
no action call, or without a specified valid subspace, imposes no constraint on the schedule. -/
def ScheduleHasError (proc : EvalProcedure α) (schedule : EvalSchedule) : Prop :=
  proc.procedure.program.maxOperations true = 0 ∨
    match proc.semantic with
    | none => True
    | some ⟨D, h⟩ =>
        FixedSchedule.HasError (D := D) (h.symm ▸ schedule proc.b proc.width proc.pp)
          (actionError proc.b)

end EvalProcedure

/-- The shared syntax of `def:qlhe` and `def:qfhe`, paper-v3 prelims.tex at 42f397fa.
Keys and ciphertexts are classical words. In the intended instances KeyGen samples the setup
and puts the description in the keys. The syntax leaves setup sampling to the scheme instance.
Decryption is deterministic (L40). -/
structure QuantumScheme (Depth : Type) where
  keyGen : ℕ → Depth → ProbComp QuantumKeys
  encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)
  decrypt : ℕ → List Bool → List Bool → Bool
  evaluate : ℕ → List Bool → Option BooleanCircuit → List (List Bool) → EvalProcedure (List Bool)
  implementation : ℕ → EvalSchedule

/-- Levelled key generation receives a depth bound. -/
abbrev QuantumLevelledScheme := QuantumScheme ℕ

/-- Fully homomorphic key generation has no depth input. -/
abbrev QuantumFHEScheme := QuantumScheme Unit

/-- The IND-CPA input is the framed public key, evaluation key and challenge ciphertext. -/
def quantumINDCPAWord (pk evk ciphertext : List Bool) : List Bool :=
  encProd encBits (encProd encBits encBits) (pk, evk, ciphertext)

namespace QuantumScheme

variable {Depth : Type} (E : QuantumScheme Depth)

/-- Raw circuit words are decoded at the public entry point. -/
def evaluateRaw (lam : ℕ) (evk word : List Bool) (ciphertexts : List (List Bool)) :
    EvalProcedure (List Bool) := E.evaluate lam evk (BooleanCircuit.decode word) ciphertexts

/-- The law of classical keys, including the randomness of Setup inside key generation. -/
noncomputable def keyLaw (lam : ℕ) (depth : Depth) : PMF QuantumKeys :=
  ProbComp.eval (E.keyGen lam depth)

/-- A fresh execution with a specified fixed schedule and the full record. -/
noncomputable def runEvalWithSchedule (lam : ℕ) (schedule : EvalSchedule) (evk : List Bool)
    (C : BooleanCircuit) (ciphertexts : List (List Bool)) : PMF (List Bool × List Bool) :=
  (E.evaluate lam evk (some C) ciphertexts).runRecorded schedule

/-- A fresh execution with the scheme's installed action implementation. -/
noncomputable def runEval (lam : ℕ) (evk : List Bool) (C : BooleanCircuit)
    (ciphertexts : List (List Bool)) : PMF (List Bool × List Bool) :=
  E.runEvalWithSchedule lam (E.implementation lam) evk C ciphertexts

/-- Cover all supported keys and all supported fresh ciphertext lists in a correctness run. -/
def OnHonestEvalInputs (lam : ℕ) (depth : Depth) (C : BooleanCircuit) (bits : List Bool)
    (property : EvalProcedure (List Bool) → Prop) : Prop :=
  ∀ keys ∈ (E.keyLaw lam depth).support,
    ∀ ciphertexts ∈ (ProbComp.eval (bits.mapM (E.encrypt lam keys.publicKey))).support,
      property (E.evaluate lam keys.evalKey (some C) ciphertexts)

/-- The schedule meets the required precision throughout the correctness experiment. -/
def HonestEvalImplementationsHaveError (lam : ℕ) (schedule : EvalSchedule) (depth : Depth)
    (C : BooleanCircuit) (bits : List Bool) : Prop :=
  E.OnHonestEvalInputs lam depth C bits fun proc => proc.ScheduleHasError schedule

/-- Fresh encryption draws and an independent fresh Eval give the correctness experiment. -/
noncomputable def correctnessGameWithSchedule (lam : ℕ) (schedule : EvalSchedule)
    (depth : Depth) (C : BooleanCircuit) (bits : List Bool) : Game :=
  (E.keyLaw lam depth).bind fun keys =>
    (ProbComp.eval (bits.mapM (E.encrypt lam keys.publicKey))).bind fun ciphertexts =>
      (E.runEvalWithSchedule lam schedule keys.evalKey C ciphertexts).map fun (_, output) =>
        E.decrypt lam keys.secretKey output != C.eval (fun i => bits[i.val]?.getD false)

/-- Compactness is checked at every output leaf for each supported evaluation key, in
particular under every fixed implementation schedule and on the raw entry point. -/
def Compact (width : ℕ → ℕ) : Prop :=
  PolynomiallyBounded width ∧
    ∀ lam depth keys, keys ∈ (E.keyLaw lam depth).support →
      ∀ word ciphertexts, (E.evaluateRaw lam keys.evalKey word ciphertexts).procedure.program.AllLeaves
        fun output => output.length ≤ width lam

/-- The strict levelled form has supported secret-key length independent of depth. One
Decryption algorithm already serves every depth by the syntax. -/
def Strict (width : ℕ → ℕ) : Prop :=
  ∀ lam depth keys, keys ∈ (E.keyLaw lam depth).support → keys.secretKey.length = width lam

/-- The public-key IND-CPA view with a fresh ciphertext. -/
noncomputable def indCPALaw (lam : ℕ) (depth : Depth) (message : Bool) : PMF (List Bool) :=
  (E.keyLaw lam depth).bind fun keys =>
    (ProbComp.eval (E.encrypt lam keys.publicKey message)).map fun ciphertext =>
      quantumINDCPAWord keys.publicKey keys.evalKey ciphertext

/-- Bit IND-CPA at a depth schedule, with both public keys available to a quantum test. -/
def INDCPA (depths : ℕ → Depth) : Prop :=
  QuantumTest.EnsemblesIndistinguishable
    (fun lam => E.indCPALaw lam (depths lam) false) (fun lam => E.indCPALaw lam (depths lam) true)

end QuantumScheme

/-- Levelled correctness under every fixed schedule of the prescribed precision (L38, L41). -/
def QuantumLevelledScheme.Correct (E : QuantumLevelledScheme) : Prop :=
  ∀ (depths : ℕ → ℕ) (circuits : ℕ → BooleanCircuit) (bits : ℕ → List Bool)
    (schedule : ℕ → EvalSchedule),
    PolynomiallyBounded depths → PolynomiallyBounded (fun lam => (circuits lam).1) →
    (∀ lam, (circuits lam).depth ≤ depths lam) → (∀ lam, (bits lam).length = (circuits lam).1) →
    (∀ lam, E.HonestEvalImplementationsHaveError lam (schedule lam) (depths lam)
      (circuits lam) (bits lam)) →
    Negligible fun lam => (E.correctnessGameWithSchedule lam (schedule lam) (depths lam)
      (circuits lam) (bits lam)).succProbability

/-- FHE correctness under fixed schedules, counting gates with arbitrary arity (L29). -/
def QuantumFHEScheme.Correct (E : QuantumFHEScheme) : Prop :=
  ∀ (circuits : ℕ → BooleanCircuit) (bits : ℕ → List Bool) (schedule : ℕ → EvalSchedule),
    PolynomiallyBounded (fun lam => (circuits lam).2.size) →
    (∀ lam, (bits lam).length = (circuits lam).1) →
    (∀ lam, E.HonestEvalImplementationsHaveError lam (schedule lam) () (circuits lam) (bits lam)) →
    Negligible fun lam =>
      (E.correctnessGameWithSchedule lam (schedule lam) () (circuits lam) (bits lam)).succProbability

end LevelledHE.G
