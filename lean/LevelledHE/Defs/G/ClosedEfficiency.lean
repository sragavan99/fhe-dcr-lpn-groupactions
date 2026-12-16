module

public import LevelledHE.Defs.G.ClosedEval
public import LevelledHE.Defs.G.SchemeEfficiency

/-! # Running times and compactness of the explicit closed scheme -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Encoding Cslib.Probability Filter
open Turing.MultiTapeTM (encUnary)

/-- The `λ + |C|` bound covers a canonical circuit word with one raw operand per input
wire, each at most the larger of the two advertised ciphertext widths. Both this bound
and the whole-encoding bound require a supported evaluation key. The whole-encoding
bound also covers longer malformed operands. -/
def ClosedEvalDomain (F : ActionFamily) (C : P2.BooleanCircuit) : Set QuantumEvalInput :=
  {x |
    let p := params x.lam
    x.circuit = P2.BooleanCircuit.enc C ∧ x.ciphertexts.length = C.1 ∧
    (∃ keys ∈ ((closedScheme F).keyLaw x.lam ()).support, keys.evalKey = x.evalKey) ∧
    ∀ ct ∈ x.ciphertexts, ct.length ≤ max (1 + 2 * F.pointBits p.b) (closedEvalWidth p)}

/-- The classical machine certificates and Eval procedure costs, with one polynomial in
the quantities of `lem:g-closed-efficiency`. The closed syntax supplies no depth bound. -/
def ClosedEfficiency (F : ActionFamily) : Prop :=
  let E := closedScheme F
  ∃ P : Polynomial ℕ,
    TimedOn (encProd encUnary (encSubsingleton Unit)) P2.encQuantumKeys E.keyGenOn
      (fun _ : Unit => Set.univ) (fun _ input => P.eval input.1) ∧
    (∀ lam keys, keys ∈ (E.keyLaw lam ()).support →
      max keys.publicKey.length (max keys.evalKey.length keys.secretKey.length) ≤ P.eval lam) ∧
    TimedOn (encProd encUnary (encProd encBits encBool)) encBits E.encryptOn
      (fun _ : Unit => {input | ∃ keys ∈ (E.keyLaw input.1 ()).support, keys.publicKey = input.2.1})
      (fun _ input => P.eval input.1) ∧
    DetTimedOn (encProd encUnary (encProd encBits encBits)) encBool E.decryptOn
      (fun _ : Unit => {input | ∃ keys ∈ (E.keyLaw input.1 ()).support, keys.secretKey = input.2.1})
      (fun _ input => P.eval input.1) ∧
    E.EvalWorkBoundOn (ClosedEvalDomain F) (fun C x => P.eval (x.lam + C.size)) ∧
    E.ClassicalEfficient (encSubsingleton Unit) ∧ E.EvalEfficient

/-- The qubit budget counts at most one internal gate per original wire and the final
identity, with the same gate capacity and slot width as the actual evaluator. -/
def closedEvalQubitBound (p : Params) (width size : ℕ) : ℕ :=
  let stages := size + 1
  stages * closedLaneCapacity p stages * evalLaneQubits p.grid width p.J p.v
    (closedSelectionCapacity p stages)

/-- Each lane has at most `max(1, J)` terms and at most one coherent action in each trial.
Ordinary gates and measurements are charged in the procedure work certificate. -/
def closedEvalActionBound (p : Params) (size : ℕ) : ℕ :=
  let stages := size + 1
  stages * closedLaneCapacity p stages * max 1 p.dictionaryList.length * phaseTermCap p.J p.v

end LevelledHE.G
