module

public import LevelledHE.Defs.P2.Scheme

/-!
# Efficiency at the procedure level

Paper-v2 prelims.tex at f625dadd, `def:qlhe` and `def:qfhe`.
Partial (L25). The machine certificates bound the classical work to describe the procedure
and to choose each command using its earlier outcomes. The bounds also count qubits and
ordinary operations and calls to the three primitives. Compilation into the paper's single
gate-level circuit, with implementation sizes charged, is a later obligation under L25.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Encoding Cslib.Probability

/-- The public description, unary security parameter and depth argument to key generation. -/
abbrev encQuantumKeyGenInput {Depth : Type} (depth : Depth ↪ List Bool) :
    List Bool × ℕ × Depth ↪ List Bool :=
  encProd encBits (encProd Turing.MultiTapeTM.encUnary depth)

/-- The setup word, unary security parameter, public key and message bit. -/
abbrev encQuantumEncInput :
    List Bool × ℕ × List Bool × Bool ↪ List Bool :=
  encProd encBits (encProd Turing.MultiTapeTM.encUnary (encProd encBits encBool))

/-- The setup word, unary security parameter, secret key and ciphertext. -/
abbrev encQuantumDecInput :
    List Bool × ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd Turing.MultiTapeTM.encUnary (encProd encBits encBits))

/-- Raw inputs of Eval, before the circuit and key formats are checked. -/
structure QuantumEvalInput where
  pp : List Bool
  lam : ℕ
  evalKey : List Bool
  circuit : List Bool
  ciphertexts : List (List Bool)

/-- The uniform input encoding of the Eval builder, including the raw circuit word. -/
def encQuantumEvalInput : QuantumEvalInput ↪ List Bool :=
  (⟨fun x => (x.pp, x.lam, x.evalKey, x.circuit, x.ciphertexts), by
    intro a b h
    cases a
    cases b
    simp_all⟩ : QuantumEvalInput ↪
      List Bool × ℕ × List Bool × List Bool × List (List Bool)).trans
    (encProd encBits (encProd Turing.MultiTapeTM.encUnary
      (encProd encBits (encProd encBits (encList encBits)))))

/-- The finite description from the builder, number of operations already done, and earlier
measurement outcomes. -/
abbrev QuantumControllerInput := List Bool × ℕ × List Bool

/-- The input encoding for the shared classical controller. -/
abbrev encQuantumControllerInput : QuantumControllerInput ↪ List Bool :=
  encProd encBits (encProd encNat encBits)

namespace QuantumScheme

variable {Depth : Type} (E : QuantumScheme Depth)

/-- Key generation as a single encoded-input algorithm. -/
def keyGenOn (x : List Bool × ℕ × Depth) : ProbComp QuantumKeys :=
  E.keyGen x.1 x.2.1 x.2.2

/-- Encryption as a single encoded-input algorithm. -/
def encryptOn (x : List Bool × ℕ × List Bool × Bool) : ProbComp (List Bool) :=
  E.encrypt x.1 x.2.1 x.2.2.1 x.2.2.2

/-- Decryption as a single encoded-input algorithm. -/
def decryptOn (x : List Bool × ℕ × List Bool × List Bool) : Bool :=
  E.decrypt x.1 x.2.1 x.2.2.1 x.2.2.2

/-- The algorithm supplying the evaluator's exact procedure. -/
def evaluateOn (x : QuantumEvalInput) :
    Procedure (E.setup x.lam).1 (E.setup x.lam).2.pointBits (List Bool) :=
  E.evaluateRaw x.pp x.lam x.evalKey x.circuit x.ciphertexts

/-- Partial (L25). One deterministic machine builds the encoded description and fresh-register
size. A second determines each command and the final output, using only the description and
the operation and outcome prefix. The certificates are for whole-input deterministic machines.
On the indicated input domain the register size and commands agree with the exact procedure.
The machine outputs are defined on all inputs, including descriptions outside that domain.
The budget bounds the builder, the controller calls including the final output, the qubits and the
largest operation count. -/
def EvalWorkBoundOn {Index : Type} (domain : Index → Set QuantumEvalInput)
    (budget : Index → QuantumEvalInput → ℕ) : Prop :=
  ∃ (description : QuantumEvalInput → List Bool)
    (qubits : QuantumEvalInput → ℕ)
    (controller : QuantumControllerInput → Option (List Bool))
    (buildTime buildSpace commandTimeBound : QuantumEvalInput → ℕ)
    (controlTime controlSpace : QuantumControllerInput → ℕ),
    Turing.MultiTapeTM.ComputableInTimeAndSpace
      (fun x => (qubits x, description x))
      encQuantumEvalInput (encProd Turing.MultiTapeTM.encUnary encBits) buildTime buildSpace ∧
    Turing.MultiTapeTM.ComputableInTimeAndSpace controller
      encQuantumControllerInput (encOption encBits) controlTime controlSpace ∧
    ∀ i x, x ∈ domain i →
      let proc := E.evaluateOn x
      let steps := proc.program.maxOperations false
      qubits x = proc.qubits ∧
      buildTime x + qubits x + steps + (steps + 1) * commandTimeBound x ≤ budget i x ∧
        ∀ step history, step ≤ steps → history.length ≤ step →
          let query : QuantumControllerInput := (description x, step, history)
          controlTime query ≤ commandTimeBound x ∧
            controller query = proc.program.command id step history

/-- The classical algorithms run in polynomial time on their full encodings as in Part I
(L14′ and L16). The supplied setup word itself is polynomially bounded at the security parameter. -/
def ClassicalEfficient (encDepth : Depth ↪ List Bool) : Prop :=
  PolynomiallyBounded (fun lam => (E.pp lam).length) ∧
    IsPPTOn (encQuantumKeyGenInput encDepth) encQuantumKeys E.keyGenOn ∧
    IsPPTOn encQuantumEncInput encBits E.encryptOn ∧
    Turing.MultiTapeTM.ComputableInPolyTime E.decryptOn encQuantumDecInput encBool

/-- Partial (L25). Eval has a polynomial bound in the whole encoded input, on the designated
public descriptions and arbitrary raw keys, circuit words and ciphertexts. -/
def EvalEfficient : Prop :=
  ∃ P : Polynomial ℕ,
    E.EvalWorkBoundOn (fun _ : Unit => {x | x.pp = E.pp x.lam})
      (fun _ x => P.eval (encQuantumEvalInput x).length)

end QuantumScheme

/-- The conditions of `def:qlhe`, with fixed-schedule correctness (L41) and procedure-level
efficiency (Partial (L25)). Strict secret-key length is the separate predicate
`QuantumScheme.Strict`.
**Stronger (L40).** The scheme syntax requires deterministic Dec. -/
structure IsQuantumLevelledHE (E : QuantumLevelledScheme) (ciphertextWidth : ℕ → ℕ) : Prop where
  correct : QuantumLevelledScheme.Correct E
  supportedCalls : ∀ lam L (C : BooleanCircuit) (bits : List Bool),
    C.depth ≤ L → bits.length = C.1 → E.HonestEvalSupported lam L C bits
  compact : E.Compact ciphertextWidth
  classicalEfficient : E.ClassicalEfficient Turing.MultiTapeTM.encUnary
  evaluateEfficient : E.EvalEfficient
  secure : ∀ depths : ℕ → ℕ, PolynomiallyBounded depths → E.INDCPA depths

/-- The one-hop conditions of `def:qfhe` with fixed-schedule correctness (L41). Adaptive
multi-hop correctness is a separate condition on the same scheme. Efficiency is at procedure
level (Partial (L25)).
**Stronger (L40).** The scheme syntax requires deterministic Dec. -/
structure IsQuantumFHE (E : QuantumFHEScheme) (ciphertextWidth : ℕ → ℕ) : Prop where
  correct : QuantumFHEScheme.Correct E
  supportedCalls : ∀ lam (C : BooleanCircuit) (bits : List Bool),
    bits.length = C.1 → E.HonestEvalSupported lam () C bits
  compact : E.Compact ciphertextWidth
  classicalEfficient : E.ClassicalEfficient (encSubsingleton Unit)
  evaluateEfficient : E.EvalEfficient
  secure : E.INDCPA (fun _ => ())

end LevelledHE.P2
