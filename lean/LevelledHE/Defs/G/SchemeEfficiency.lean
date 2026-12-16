module

public import LevelledHE.Defs.G.Scheme
public import LevelledHE.Defs.P2.SchemeEfficiency

/-! # Classical machine certificates and evaluator work in the procedure model -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Encoding Cslib.Probability
open Turing.MultiTapeTM (encUnary ComputableInTimeAndSpace)

/-- The raw input to the evaluator's classical builder, including the encoded circuit. -/
structure QuantumEvalInput where
  lam : ℕ
  evalKey : List Bool
  circuit : List Bool
  ciphertexts : List (List Bool)

/-- The uniform encoding of the builder input, with the security parameter in unary. -/
def encQuantumEvalInput : QuantumEvalInput ↪ List Bool :=
  (⟨fun x => (x.lam, x.evalKey, x.circuit, x.ciphertexts), by
      intro a b h
      cases a
      cases b
      simpa using h⟩ : QuantumEvalInput ↪ ℕ × List Bool × List Bool × List (List Bool)).trans
    (encProd encUnary (encProd encBits (encProd encBits (encList encBits))))

namespace QuantumScheme

variable {Depth : Type} (E : QuantumScheme Depth)

/-- The single encoded-input key-generating algorithm. -/
def keyGenOn (x : ℕ × Depth) : ProbComp P2.QuantumKeys := E.keyGen x.1 x.2

/-- The single encoded-input encryption algorithm. -/
def encryptOn (x : ℕ × List Bool × Bool) : ProbComp (List Bool) := E.encrypt x.1 x.2.1 x.2.2

/-- The single encoded-input deterministic decryption algorithm. -/
def decryptOn (x : ℕ × List Bool × List Bool) : Bool := E.decrypt x.1 x.2.1 x.2.2

/-- The raw evaluator-builder entry point with its fields grouped. -/
def evaluateOn (x : QuantumEvalInput) : EvalProcedure (List Bool) :=
  E.evaluateRaw x.lam x.evalKey x.circuit x.ciphertexts

/-- The given key field can arise from a supported key-generation result. -/
def SupportedKey (lam : ℕ) (depth : Depth) (field : P2.QuantumKeys → List Bool)
    (word : List Bool) : Prop :=
  ∃ keys ∈ (E.keyLaw lam depth).support, field keys = word

/-- The classical algorithms have total machine realizations. The polynomial Enc and Dec
clocks concern supported public and secret keys, respectively, as in `def:lhe`. The budgets are
measured on the whole encoded input (D5, L60), so the Dec budget includes the length of an
oversized ciphertext. The paper's word RAM permits a prefix read. The KeyGen clock is polynomial
in the encoded input, with the security parameter in unary. -/
def ClassicalEfficient (encDepth : Depth ↪ List Bool) : Prop :=
  IsPPTOn (encProd encUnary encDepth) P2.encQuantumKeys E.keyGenOn ∧
    (let input := encProd encUnary (encProd encBits encBool)
     ∃ P : Polynomial ℕ, TimedOn input encBits E.encryptOn
      (fun index : ℕ × Depth => {x | x.1 = index.1 ∧
        E.SupportedKey index.1 index.2 P2.QuantumKeys.publicKey x.2.1})
      (fun _ x => P.eval (input x).length)) ∧
    (let input := encProd encUnary (encProd encBits encBits)
     ∃ P : Polynomial ℕ, DetTimedOn input encBool E.decryptOn
      (fun index : ℕ × Depth => {x | x.1 = index.1 ∧
        E.SupportedKey index.1 index.2 P2.QuantumKeys.secretKey x.2.1})
      (fun _ x => P.eval (input x).length))

/-- Partial (L25). One deterministic machine writes the procedure description and its
fresh-register size. A second writes each command or the output from the description,
instruction count and earlier outcomes. The certificate charges the builder and controller
work, all allocated qubits, and the largest operation count. Each action call counts as one
operation and uses the interface of `lem:g-implement`. At supported descriptions and the prescribed
tape width, `ActionFamily.cohTime` bounds the generator time and the encoded size of its circuit
polynomially in `b`. The tape width is also polynomial in `b`. The paper's Eval bound absorbs the
cost of generating and applying the circuit. -/
def EvalWorkBoundOn {Index : Type} (domain : Index → Set QuantumEvalInput)
    (budget : Index → QuantumEvalInput → ℕ) : Prop :=
  ∃ (description : QuantumEvalInput → List Bool)
    (qubits : QuantumEvalInput → ℕ)
    (controller : P2.QuantumControllerInput → Option (List Bool))
    (buildTime buildSpace commandTimeBound : QuantumEvalInput → ℕ)
    (controlTime controlSpace : P2.QuantumControllerInput → ℕ),
    ComputableInTimeAndSpace (fun x => (qubits x, description x))
      encQuantumEvalInput (encProd encUnary encBits) buildTime buildSpace ∧
    ComputableInTimeAndSpace controller P2.encQuantumControllerInput (encOption encBits)
      controlTime controlSpace ∧
    ∀ i x, x ∈ domain i →
      let proc := (E.evaluateOn x).procedure
      let steps := proc.program.maxOperations false
      Program.OnlyAction proc.program ∧ qubits x = proc.qubits ∧
      buildTime x + qubits x + steps + (steps + 1) * commandTimeBound x ≤ budget i x ∧
        ∀ step history, step ≤ steps → history.length ≤ step →
          let query : P2.QuantumControllerInput := (description x, step, history)
          controlTime query ≤ commandTimeBound x ∧ controller query = proc.program.command id step history

/-- The total evaluator has a polynomial procedure-level work bound for evaluation keys in
KeyGen's support. Its budget uses the whole encoded input, including oversized operands
(D5, L60). -/
def EvalEfficient : Prop :=
  ∃ P : Polynomial ℕ,
    E.EvalWorkBoundOn (fun index : ℕ × Depth => {x | x.lam = index.1 ∧
      E.SupportedKey index.1 index.2 P2.QuantumKeys.evalKey x.evalKey})
      (fun _ x => P.eval (encQuantumEvalInput x).length)

end QuantumScheme

/-- The levelled encryption conditions of `def:qlhe`. The installed evaluator schedule meets
the declared precision eventually. Strict secret-key width is stated by `QuantumScheme.Strict`. -/
structure IsQuantumLevelledHE (E : QuantumLevelledScheme) (ciphertextWidth : ℕ → ℕ) : Prop where
  correct : QuantumLevelledScheme.Correct E
  installedPrecision : ∀ᶠ lam in Filter.atTop, ∀ depth (C : P2.BooleanCircuit) bits,
    C.depth ≤ depth → bits.length = C.1 →
    E.HonestEvalImplementationsHaveError lam (E.implementation lam) depth C bits
  compact : E.Compact ciphertextWidth
  classicalEfficient : E.ClassicalEfficient encUnary
  evaluateEfficient : E.EvalEfficient
  secure : ∀ depths : ℕ → ℕ, PolynomiallyBounded depths → E.INDCPA depths

/-- The one-hop encryption conditions of `def:qfhe`. The adaptive requirement uses the same
scheme and its full-record semantics. -/
structure IsQuantumFHE (E : QuantumFHEScheme) (ciphertextWidth : ℕ → ℕ) : Prop where
  correct : QuantumFHEScheme.Correct E
  installedPrecision : ∀ᶠ lam in Filter.atTop, ∀ (C : P2.BooleanCircuit) bits,
    bits.length = C.1 → E.HonestEvalImplementationsHaveError lam (E.implementation lam) () C bits
  compact : E.Compact ciphertextWidth
  classicalEfficient : E.ClassicalEfficient (encSubsingleton Unit)
  evaluateEfficient : E.EvalEfficient
  secure : E.INDCPA (fun _ => ())

end LevelledHE.G
