module

public import LevelledHE.Defs.G.ClosedEfficiency

@[expose] public section

namespace LevelledHE.Statements

open G Cslib.Probability Filter

/-- `lem:g-closed-efficiency`, paper-v3 g_cycle.tex at 42f397fa.
One polynomial in `λ` bounds KeyGen, supported key lengths, Enc on supported public keys,
and Dec on supported secret keys with any ciphertext word. The same polynomial in `λ + |C|`
bounds Eval on `ClosedEvalDomain`, counting input wires in `|C|`. This domain requires a
supported evaluation key, the canonical circuit word, one operand per input wire, and
each operand at most the larger of the two ciphertext widths. Longer malformed operands
on supported evaluation keys are covered by the whole-encoding clock (D5). The exact
output width holds at every raw Eval leaf. Partial (L25). The certificates charge the
procedure's builder, controller, qubits and operations. Compilation of the full evaluator
into the fixed gate set is deferred. -/
def lem_g_closed_efficiency : Prop :=
  (∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ lam : ℕ in atTop,
    (closedEvalWidth (G.params lam) : ℝ) ≤
      B * (Real.logb 2 lam) ^ (K * Real.sqrt (Real.logb 2 (Real.logb 2 lam)))) ∧
  ∀ F : ActionFamily,
    let E := closedScheme F
    ClosedEfficiency F ∧
    (∀ lam evk circuit ciphertexts,
      let proc := (E.evaluateRaw lam evk circuit ciphertexts).procedure
      proc.program.AllLeaves (fun output => output.length = closedEvalWidth (G.params lam))) ∧
    ∀ lam (C : P2.BooleanCircuit) keys, keys ∈ (E.keyLaw lam ()).support →
      ∀ ciphertexts,
        let p := G.params lam
        let proc := (E.evaluate lam keys.evalKey (some C) ciphertexts).procedure
        proc.qubits ≤ closedEvalQubitBound p (F.pointBits p.b) C.size ∧
        proc.program.maxOperations true ≤ closedEvalActionBound p C.size

end LevelledHE.Statements
