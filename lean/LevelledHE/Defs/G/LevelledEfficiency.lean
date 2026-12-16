module

public import LevelledHE.Defs.G.LevelledEval
public import LevelledHE.Defs.G.SchemeEfficiency

/-! # The sharp formatted-input bounds of `lem:g-efficiency` -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Encoding Cslib.Probability
open P2 (BooleanCircuit)
open Turing.MultiTapeTM (encUnary)

/-- The parameter data computed before generating keys or building Eval. The size `J` is
computed by the binomial sum; this word does not enumerate all dictionary subsets. -/
def levelledParameterWord (lam : ℕ) : List Bool :=
  let p := params lam
  let main := [p.v, p.e, p.b, p.r, p.Q, p.uBits, p.U, p.c, p.W, p.E, p.j, p.g, p.J, p.nu]
  let recurrences := (List.range (p.c * p.U)).flatMap fun i => [p.kappa (i + 1), p.degree (i + 1)]
  encList encNat (main ++ p.primes ++ List.ofFn p.crtWeight ++ recurrences)

/-- The tape-model domain of the sharp bound includes a supported evaluation key, the
circuit encoding, and exactly one operand per input wire, each at most twice the point
width. Circuit size includes its input wires. The whole-encoding bound in
`QuantumScheme.EvalEfficient` also covers large malformed operands at supported keys. -/
def LevelledEvalDomain (F : ActionFamily) (index : ℕ × BooleanCircuit) : Set QuantumEvalInput :=
  {x | (levelledScheme F).SupportedKey x.lam index.1 P2.QuantumKeys.evalKey x.evalKey ∧
    x.circuit = BooleanCircuit.enc index.2 ∧ x.ciphertexts.length = index.2.1 ∧
      ∀ w ∈ x.ciphertexts, w.length ≤ 2 * F.pointBits (params x.lam).b}

/-- The classical algorithms and evaluated procedure have machine certificates with one
polynomial on the indicated inputs (D5, L25, L60). KeyGen's tape clock is polynomial in
`(L+1)(λ+1)`, allowing superlinear growth in `L`. Public and evaluation key lengths retain
respectively the constant and linear factors in the public depth bound. The sharp Enc and Dec
clocks use supported keys and are polynomial in `λ`, with arbitrary ciphertexts for Dec. -/
def LevelledEfficiency (F : ActionFamily) : Prop :=
  let E := levelledScheme F
  ∃ P : Polynomial ℕ,
    DetTimedOn encNat encBits levelledParameterWord (fun _ : Unit => Set.univ)
      (fun _ lam => P.eval (params lam).b) ∧
    TimedOn (encProd encUnary encUnary) P2.encQuantumKeys E.keyGenOn (fun _ : Unit => Set.univ)
      (fun _ x => P.eval ((x.2 + 1) * (x.1 + 1))) ∧
    (∀ lam L keys, keys ∈ (E.keyLaw lam L).support →
      keys.publicKey.length ≤ P.eval lam ∧ keys.evalKey.length ≤ (L + 1) * P.eval lam ∧
        keys.secretKey.length = (params lam).b) ∧
    TimedOn (encProd encUnary (encProd encBits encBool)) encBits E.encryptOn
      (fun L : ℕ => {x | E.SupportedKey x.1 L P2.QuantumKeys.publicKey x.2.1})
      (fun _ x => P.eval x.1) ∧
    DetTimedOn (encProd encUnary (encProd encBits encBits)) encBool E.decryptOn
      (fun L : ℕ => {x | E.SupportedKey x.1 L P2.QuantumKeys.secretKey x.2.1})
      (fun _ x => P.eval x.1) ∧
    E.EvalWorkBoundOn (LevelledEvalDomain F) (fun index x => P.eval (x.lam + index.1 + index.2.size)) ∧
    E.ClassicalEfficient encUnary ∧ E.EvalEfficient

/-- The node and slot bounds for the actual evaluator, including both malformed branches
and the separate output selections. The cap of `lem:g-phase` bounds each slot's action calls. -/
def LevelledOperationBound (F : ActionFamily) : Prop :=
  let E := levelledScheme F
  ∀ lam L (C : BooleanCircuit) keys, keys ∈ (E.keyLaw lam L).support →
    ∀ ciphertexts : List (List Bool),
      let p := params lam
      let sigma := (levelledNodes C L).length
      let count := p.nuIn sigma
      let proc := (E.evaluate lam keys.evalKey (some C) ciphertexts).procedure
      let laneWidth := evalLaneQubits p.grid (F.pointBits p.b) p.J p.v (levelledSelectionBits p sigma)
      sigma ≤ (L + 1) * C.size ∧
      proc.qubits ≤ sigma * count * laneWidth + p.nu * Nat.log2 count ∧
      proc.program.maxOperations true ≤ sigma * count * phaseTrialCap p.J p.v

/-- Every Eval leaf, including a malformed-input fallback, represents exactly the fixed
number of canonical lane words. -/
def LevelledOutputFormat (F : ActionFamily) : Prop :=
  ∀ lam evk circuit ciphertexts,
    let p := params lam
    ((levelledScheme F).evaluateRaw lam evk circuit ciphertexts).procedure.program.AllLeaves
      fun output => output.length = levelledOutputWidth p ∧
        ∃ lanes : List (Lane p.grid), lanes.length = p.nu ∧ bundleWord lanes = output

/-- The explicit form of `v^{O(√log v)}` in terms of the security parameter. The added
subpolynomial clause uses the same width function. -/
def LevelledWidthBound (B : ℝ) (width : ℕ → ℕ) : Prop :=
  (∀ᶠ lam : ℕ in Filter.atTop,
    (width lam : ℝ) ≤ (Real.logb 2 lam) ^ (B * Real.sqrt (Real.logb 2 (Real.logb 2 lam)))) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ lam : ℕ in Filter.atTop, (width lam : ℝ) ≤ (lam : ℝ) ^ ε

end LevelledHE.G
