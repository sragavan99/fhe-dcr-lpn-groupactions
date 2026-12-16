module

public import LevelledHE.Defs.P2.Procedures
public import LevelledHE.Defs.P2.OperationGenerators
public import LevelledHE.Defs.AppCircuit
public import LevelledHE.Defs.HE
public import LevelledHE.Defs.Params

/-!
# Classical-key encryption with a quantum evaluator

Paper-v2 prelims.tex at f625dadd, `def:qlhe` and `def:qfhe`. A scheme gives its public setup
at each parameter. Its algorithms receive the setup word and the security parameter as inputs.
Evaluation constructs a procedure with no input qubits. Its returned ciphertext is a word.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Encoding Cslib.Probability
open scoped NNReal

/-- A one-output NAND circuit with exactly the indicated input arity. -/
abbrev BooleanCircuit := Σ arity, Circuit LevelledHE.nandSignature arity 1

namespace BooleanCircuit

/-- The paper's circuit size, including input wires and gates. -/
def size (C : BooleanCircuit) : ℕ := C.1 + C.2.size

/-- The longest path ending at the designated circuit output. -/
def depth (C : BooleanCircuit) : ℕ := Circuit.depth C.2

/-- Evaluate the circuit on the supplied input values. -/
def eval (C : BooleanCircuit) (bits : Fin C.1 → Bool) : Bool :=
  C.2.eval LevelledHE.nandInterpretation bits 0

/-- The existing wire-list encoding, with no additional input wires. -/
abbrev enc : BooleanCircuit ↪ List Bool := LevelledHE.encNandCircuit

/-- Split the delimited entries of an encoded list. The input length bounds the number
of entries. The circuit decoder checks canonical framing by re-encoding the result. -/
def readFrames : ℕ → List Bool → List (List Bool)
  | fuel + 1, word@(_ :: _) =>
      undelimit word :: readFrames fuel (dropDelimited word)
  | _, _ => []

/-- Parse the existing arity, gate and output encodings. The library checks every wire and the
output arity. Re-encoding rejects noncanonical data, including malformed framing. -/
def decode (word : List Bool) : Option BooleanCircuit := do
  let arity := (undelimit word).length
  let payload := dropDelimited word
  let gateWords := undelimit payload
  let outputWords := dropDelimited payload
  let gates := (readFrames gateWords.length gateWords).map fun gate =>
    let wires := dropDelimited gate
    (LevelledHE.NandOp.nand, (readFrames wires.length wires).map LevelledHE.natOfBits)
  let outputs := (readFrames outputWords.length outputWords).map LevelledHE.natOfBits
  let circuit ← Circuit.ofCode arity 1 (gates, outputs)
  let C : BooleanCircuit := ⟨arity, circuit⟩
  if enc C = word then some C else none

end BooleanCircuit

/-- The three classical keys of the scheme. -/
structure QuantumKeys where
  publicKey : List Bool
  evalKey : List Bool
  secretKey : List Bool

/-- The three separate keys, using the existing product encoding. -/
def encQuantumKeys : QuantumKeys ↪ List Bool :=
  (⟨fun k => (k.publicKey, k.evalKey, k.secretKey), by
    intro a b h
    cases a
    cases b
    simp_all⟩ : QuantumKeys ↪ List Bool × List Bool × List Bool).trans
      (encProd encBits (encProd encBits encBits))

/-- Syntax shared by `def:qlhe` and `def:qfhe`. KeyGen's extra argument is the depth bound for
the levelled scheme and the unit value for the closed scheme. Eval receives a parsed circuit,
with `none` for a malformed word. **Stronger (L40).** Dec is deterministic in both constructions. -/
structure QuantumScheme (Depth : Type) where
  setup : (lam : ℕ) → Σ κ, GroupAction κ
  keyGen : List Bool → ℕ → Depth → ProbComp QuantumKeys
  encrypt : List Bool → ℕ → List Bool → Bool → ProbComp (List Bool)
  decrypt : List Bool → ℕ → List Bool → List Bool → Bool
  evaluate : List Bool → (lam : ℕ) → List Bool → Option BooleanCircuit → List (List Bool) →
    Procedure (setup lam).1 (setup lam).2.pointBits (List Bool)

/-- The depth bound is an input to KeyGen. -/
abbrev QuantumLevelledScheme := QuantumScheme ℕ

/-- Key generation has no depth input. -/
abbrev QuantumFHEScheme := QuantumScheme Unit

/-- The paper's flat IND-CPA view where the public fields have fixed widths. The circuit's
nonuniform index gives the security parameter. -/
def quantumINDCPAWord (pp : List Bool) (_ : ℕ) (pk evk ciphertext : List Bool) : List Bool :=
  pp ++ pk ++ evk ++ ciphertext

/-- The general IND-CPA input encodes `pp`, the unary security parameter, both public keys and the
challenge ciphertext. The field boundaries are retained when the field lengths vary. -/
def quantumINDCPAFramedWord (pp : List Bool) (lam : ℕ) (pk evk ciphertext : List Bool) : List Bool :=
  encProd encBits (encProd Turing.MultiTapeTM.encUnary
    (encProd encBits (encProd encBits encBits))) (pp, lam, pk, evk, ciphertext)

namespace QuantumTest

/-- Pad a delimited word on the right to the test's input width. Fitting words retain their exact
contents, including their original length. -/
def padInput (width : ℕ) (word : List Bool) : List Bool :=
  let framed := delimit word
  framed ++ List.replicate (width - framed.length) false

/-- Both laws have an encoding that fits the advertised number of input qubits. -/
def Fits (width : ℕ) (P : PMF (List Bool)) : Prop :=
  ∀ w ∈ P.support, (delimit w).length ≤ width

/-- Polynomial-size nonuniform quantum indistinguishability. The same input width and padding
are used in both experiments. Eventual fit disregards finitely many security parameters. -/
def EnsemblesIndistinguishable (P Q : ℕ → PMF (List Bool)) : Prop :=
  ∀ A : Family, PolynomialSize A →
    (∀ᶠ lam in Filter.atTop, Fits (A lam).inputQubits (P lam) ∧ Fits (A lam).inputQubits (Q lam)) →
    Negligible fun lam =>
      let pad := padInput (A lam).inputQubits
      (A lam).advantage ((P lam).map pad) ((Q lam).map pad)

end QuantumTest

namespace QuantumScheme

variable {Depth : Type} (E : QuantumScheme Depth)

/-- The public description corresponding to the scheme's security parameter. -/
def pp (lam : ℕ) : List Bool := (E.setup lam).2.pp

/-- A fixed schedule shared by all Eval inputs at this security parameter and public
description (L41). -/
abbrev Schedule (lam : ℕ) := FixedSchedule (E.setup lam).1 (E.setup lam).2.pointBits

/-- Eval's public entry point on raw circuit encodings. -/
def evaluateRaw (pp : List Bool) (lam : ℕ) (evk word : List Bool)
    (ciphertexts : List (List Bool)) :
    Procedure (E.setup lam).1 (E.setup lam).2.pointBits (List Bool) :=
  E.evaluate pp lam evk (BooleanCircuit.decode word) ciphertexts

/-- Generate the scheme keys with the designated public description as input. -/
noncomputable def keyLaw (lam : ℕ) (L : Depth) : PMF QuantumKeys :=
  ProbComp.eval (E.keyGen (E.pp lam) lam L)

/-- The exact law of the outcome record and the evaluated ciphertext on a valid Boolean circuit. -/
noncomputable def runEval (lam : ℕ) (evk : List Bool) (C : BooleanCircuit)
    (ciphertexts : List (List Bool)) : PMF (List Bool × List Bool) :=
  (E.evaluate (E.pp lam) lam evk (some C) ciphertexts).runExact (E.setup lam).2

/-- The full chronological record and evaluated ciphertext under the supplied fixed schedule. -/
noncomputable def runEvalWithSchedule (lam : ℕ) (schedule : E.Schedule lam) (evk : List Bool)
    (C : BooleanCircuit) (ciphertexts : List (List Bool)) : PMF (List Bool × List Bool) :=
  (E.evaluate (E.pp lam) lam evk (some C) ciphertexts).runWithScheduleRecorded (E.setup lam).2
    schedule.toImplementationSchedule

@[simp] theorem runEvalWithSchedule_exact (lam : ℕ) (evk : List Bool) (C : BooleanCircuit)
    (ciphertexts : List (List Bool)) :
    E.runEvalWithSchedule lam .exact evk C ciphertexts = E.runEval lam evk C ciphertexts := rfl

/-- The exact outcome and ciphertext law on a raw circuit word. -/
noncomputable def runEvalRaw (lam : ℕ) (evk word : List Bool) (ciphertexts : List (List Bool)) :
    PMF (List Bool × List Bool) :=
  (E.evaluateRaw (E.pp lam) lam evk word ciphertexts).runExact (E.setup lam).2

/-- The correctness experiment under one fixed schedule, drawing fresh encryption coins for
each input. -/
noncomputable def correctnessGameWithSchedule (lam : ℕ) (schedule : E.Schedule lam) (L : Depth)
    (C : BooleanCircuit) (bits : List Bool) : Game :=
  (E.keyLaw lam L).bind fun keys =>
    (ProbComp.eval (bits.mapM (E.encrypt (E.pp lam) lam keys.publicKey))).bind fun ciphertexts =>
      (E.runEvalWithSchedule lam schedule keys.evalKey C ciphertexts).map fun (_, ciphertext) =>
        E.decrypt (E.pp lam) lam keys.secretKey ciphertext != C.eval (fun i => bits[i.val]?.getD false)

/-- The correctness experiment with the exact schedule. -/
noncomputable def correctnessGame (lam : ℕ) (L : Depth) (C : BooleanCircuit)
    (bits : List Bool) : Game :=
  E.correctnessGameWithSchedule lam .exact L C bits

/-- A property of every Eval procedure in the honest correctness experiment. -/
def OnHonestEvalInputs (lam : ℕ) (L : Depth) (C : BooleanCircuit) (bits : List Bool)
    (property : List Bool → List (List Bool) →
      Procedure (E.setup lam).1 (E.setup lam).2.pointBits (List Bool) → Prop) : Prop :=
  ∀ keys ∈ (E.keyLaw lam L).support,
    ∀ ciphertexts ∈ (ProbComp.eval (bits.mapM (E.encrypt (E.pp lam) lam keys.publicKey))).support,
      property keys.evalKey ciphertexts (E.evaluate (E.pp lam) lam keys.evalKey (some C) ciphertexts)

/-- The exact run on honest key and fresh encryption draws uses the primitives on their
specified subspaces (L38). -/
def HonestEvalSupported (lam : ℕ) (L : Depth) (C : BooleanCircuit) (bits : List Bool) : Prop :=
  E.OnHonestEvalInputs lam L C bits fun _ _ proc =>
    proc.program.SupportedCalls (E.setup lam).2 proc.initialState

/-- `Params.implementationError` at this security parameter. The value is independent of the
noise and dimension exponents. -/
noncomputable def evalImplementationError (lam : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (logLam lam ^ 2)

theorem evalImplementationError_nonneg (lam : ℕ) : 0 ≤ evalImplementationError lam := by
  unfold evalImplementationError
  positivity

/-- The fixed schedule meets the paper's precision at all calls of the honest correctness
experiment, including calls on branches of zero probability under the exact semantics. -/
def HonestEvalImplementationsHaveError (lam : ℕ) (schedule : E.Schedule lam) (L : Depth)
    (C : BooleanCircuit) (bits : List Bool) : Prop :=
  E.OnHonestEvalInputs lam L C bits fun _ _ proc =>
    proc.program.ImplementationsHaveError (E.setup lam).2 schedule.toImplementationSchedule
      (evalImplementationError lam) 0 []

theorem honestEvalImplementationsHaveError_exact (lam : ℕ) (L : Depth) (C : BooleanCircuit)
    (bits : List Bool) : E.HonestEvalImplementationsHaveError lam .exact L C bits := by
  intro keys keysSupported ciphertexts ciphertextsSupported
  exact evalImplementationError_nonneg lam

/-- The supported-key compactness clause bounds the output at every program leaf, including
the defined fallback on malformed inputs, independently of arity, depth and the circuit. -/
def Compact (width : ℕ → ℕ) : Prop :=
  PolynomiallyBounded width ∧
    ∀ lam L keys, keys ∈ (E.keyLaw lam L).support →
      ∀ word ciphertexts, (E.evaluateRaw (E.pp lam) lam keys.evalKey word ciphertexts).program.AllLeaves
        fun output => output.length ≤ width lam

/-- One decryption algorithm serves every depth bound by the scheme syntax. The strict form
additionally fixes the supported secret-key length independently of depth. -/
def Strict (secretWidth : ℕ → ℕ) : Prop :=
  ∀ lam L keys, keys ∈ (E.keyLaw lam L).support → keys.secretKey.length = secretWidth lam

/-- Generate the IND-CPA word by supplying the sampled public keys and fresh ciphertext to the
specified serializer. -/
noncomputable def indCPALawUsing
    (serialize : List Bool → ℕ → List Bool → List Bool → List Bool → List Bool)
    (lam : ℕ) (L : Depth) (message : Bool) : PMF (List Bool) :=
  (E.keyLaw lam L).bind fun keys =>
    (ProbComp.eval (E.encrypt (E.pp lam) lam keys.publicKey message)).map fun ciphertext =>
      serialize (E.pp lam) lam keys.publicKey keys.evalKey ciphertext

/-- The framed public-key experiment used by the generic scheme predicate. -/
noncomputable def indCPALaw (lam : ℕ) (L : Depth) (message : Bool) : PMF (List Bool) :=
  E.indCPALawUsing quantumINDCPAFramedWord lam L message

/-- The flat public-key experiment used with the fixed-width encoding of the closed scheme. -/
noncomputable def indCPAFlatLaw (lam : ℕ) (L : Depth) (message : Bool) : PMF (List Bool) :=
  E.indCPALawUsing quantumINDCPAWord lam L message

/-- Bit IND-CPA at a depth schedule, with both public keys and the setup given to the adversary. -/
def INDCPA (depths : ℕ → Depth) : Prop :=
  QuantumTest.EnsemblesIndistinguishable
    (fun lam => E.indCPALaw lam (depths lam) false) (fun lam => E.indCPALaw lam (depths lam) true)

end QuantumScheme

/-- The correctness condition of `def:qlhe` for polynomial depths and arities under every
fixed schedule (L41) at the paper's precision on the calls of the experiment (L38). -/
def QuantumLevelledScheme.Correct (E : QuantumLevelledScheme) : Prop :=
  ∀ (depths : ℕ → ℕ) (circuits : ℕ → BooleanCircuit) (bits : ℕ → List Bool)
    (schedule : (lam : ℕ) → E.Schedule lam),
    PolynomiallyBounded depths → PolynomiallyBounded (fun n => (circuits n).1) →
    (∀ n, (circuits n).depth ≤ depths n) → (∀ n, (bits n).length = (circuits n).1) →
    (∀ n, E.HonestEvalImplementationsHaveError n (schedule n) (depths n) (circuits n) (bits n)) →
    Negligible fun n =>
      (E.correctnessGameWithSchedule n (schedule n) (depths n) (circuits n) (bits n)).succProbability

/-- The correctness condition of `def:qfhe`, with polynomial gate count, arbitrary arity (L29),
and every fixed schedule (L41) at the paper's precision on the calls of the experiment (L38). -/
def QuantumFHEScheme.Correct (E : QuantumFHEScheme) : Prop :=
  ∀ (circuits : ℕ → BooleanCircuit) (bits : ℕ → List Bool) (schedule : (lam : ℕ) → E.Schedule lam),
    PolynomiallyBounded (fun n => (circuits n).2.size) →
    (∀ n, (bits n).length = (circuits n).1) →
    (∀ n, E.HonestEvalImplementationsHaveError n (schedule n) () (circuits n) (bits n)) →
    Negligible fun n =>
      (E.correctnessGameWithSchedule n (schedule n) () (circuits n) (bits n)).succProbability

end LevelledHE.P2
