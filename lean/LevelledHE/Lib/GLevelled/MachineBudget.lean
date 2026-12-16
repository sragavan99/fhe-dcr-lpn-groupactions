module

public import LevelledHE.Defs.G.SchemeEfficiency
public import LevelledHE.Lib.Efficiency.Timing
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Cslib Cslib.Encoding
open Turing.MultiTapeTM (encUnary encUnary_apply ComputableInPolyTime ComputableInTimeAndSpace)

private theorem controllerInput_length_le (description history : List Bool) (step : ℕ) :
    (P2.encQuantumControllerInput (description, step, history)).length ≤
      2 * description.length + 2 * step + history.length + 2 := by
  have hs : (encNat step).length ≤ step := by
    change step.bits.length ≤ step
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le_self step
  simp only [P2.encQuantumControllerInput, length_encProd, encBits_apply, id_eq]
  omega

/-- A total builder with a polynomial clock on supported keys, an indexed polynomial controller,
and a bound on the number of commands give the whole-input work bound. -/
theorem evalEfficient_of_machines {Depth : Type} (E : QuantumScheme Depth)
    (qubits : QuantumEvalInput → ℕ) (description : QuantumEvalInput → List Bool)
    (command : P2.QuantumControllerInput → Option (List Bool))
    {buildTime buildSpace : QuantumEvalInput → ℕ}
    (hBuilder : ComputableInTimeAndSpace (fun x => (qubits x, description x))
      encQuantumEvalInput (encProd encUnary encBits) buildTime buildSpace)
    (hBuildBound : ∃ B : Polynomial ℕ, ∀ depth x,
      E.SupportedKey x.lam depth P2.QuantumKeys.evalKey x.evalKey →
      buildTime x ≤ B.eval (encQuantumEvalInput x).length)
    (hController : ComputableInPolyTime command P2.encQuantumControllerInput (encOption encBits))
    (hOperations : ∃ Operations : Polynomial ℕ, ∀ depth x,
      E.SupportedKey x.lam depth P2.QuantumKeys.evalKey x.evalKey →
      let proc := (E.evaluateOn x).procedure
      Program.OnlyAction proc.program ∧
      proc.program.maxOperations false ≤ Operations.eval (encQuantumEvalInput x).length)
    (hQubits : ∀ depth x, E.SupportedKey x.lam depth P2.QuantumKeys.evalKey x.evalKey →
      qubits x = (E.evaluateOn x).procedure.qubits)
    (hCommand : ∀ depth x, E.SupportedKey x.lam depth P2.QuantumKeys.evalKey x.evalKey →
      let proc := (E.evaluateOn x).procedure
      ∀ step history, step ≤ proc.program.maxOperations false → history.length ≤ step →
        command (description x, step, history) = proc.program.command id step history) :
    E.EvalEfficient := by
  obtain ⟨tc, sc, htc, _, hc⟩ := hController.exists_bounds
  obtain ⟨B, hB⟩ := hBuildBound
  obtain ⟨K, hK⟩ := htc.exists_polynomial_le
  obtain ⟨O, hO⟩ := hOperations
  let query := 2 * B + 3 * O + 2
  let commandBound (x : QuantumEvalInput) := (K.comp query).eval (encQuantumEvalInput x).length
  let budget := B + B + O + (O + 1) * (K.comp query)
  refine ⟨budget, description, qubits, command, buildTime, buildSpace, commandBound,
    fun q => tc (P2.encQuantumControllerInput q).length,
    fun q => sc (P2.encQuantumControllerInput q).length, hBuilder, hc, ?_⟩
  have hLen : ∀ x, ((encProd encUnary encBits) (qubits x, description x)).length ≤ buildTime x := by
    obtain ⟨_, _, _, _, hm⟩ := hBuilder
    exact fun x => (hm x).length_output_le
  intro index x hx
  have hKey : E.SupportedKey x.lam index.2 P2.QuantumKeys.evalKey x.evalKey := hx.1 ▸ hx.2
  obtain ⟨hOnly, hOps⟩ := hO index.2 x hKey
  let n := (encQuantumEvalInput x).length
  let steps := (E.evaluateOn x).procedure.program.maxOperations false
  have hBuildTime : buildTime x ≤ B.eval n := hB index.2 x hKey
  have hsize : qubits x ≤ B.eval n ∧ (description x).length ≤ B.eval n := by
    have h := (hLen x).trans hBuildTime
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply, id_eq] at h
    omega
  refine ⟨hOnly, hQubits index.2 x hKey, ?_, ?_⟩
  · change buildTime x + qubits x + steps + (steps + 1) * commandBound x ≤ budget.eval n
    simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hBuildTime hsize.1) hOps)
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hOps 1))
  · intro step history hs hh
    refine ⟨?_, hCommand index.2 x hKey step history hs hh⟩
    change tc (P2.encQuantumControllerInput (description x, step, history)).length ≤ commandBound x
    apply (hK _).2.trans
    simp only [commandBound, Polynomial.eval_comp]
    apply Polynomial.eval_mono K
    have hs' : step ≤ O.eval n := hs.trans hOps
    have hh' : history.length ≤ O.eval n := hh.trans hs'
    apply (controllerInput_length_le _ _ _).trans
    simp only [query, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    dsimp only [n] at hsize hs' hh'
    omega

/-- A polynomial builder on all inputs also supplies the supported-key builder clock. -/
theorem evalEfficient_of_polyTime {Depth : Type} (E : QuantumScheme Depth)
    (qubits : QuantumEvalInput → ℕ) (description : QuantumEvalInput → List Bool)
    (command : P2.QuantumControllerInput → Option (List Bool))
    (hBuilder : ComputableInPolyTime (fun x => (qubits x, description x))
      encQuantumEvalInput (encProd encUnary encBits))
    (hController : ComputableInPolyTime command P2.encQuantumControllerInput (encOption encBits))
    (hOperations : ∃ Operations : Polynomial ℕ, ∀ depth x,
      E.SupportedKey x.lam depth P2.QuantumKeys.evalKey x.evalKey →
      let proc := (E.evaluateOn x).procedure
      Program.OnlyAction proc.program ∧
      proc.program.maxOperations false ≤ Operations.eval (encQuantumEvalInput x).length)
    (hQubits : ∀ depth x, E.SupportedKey x.lam depth P2.QuantumKeys.evalKey x.evalKey →
      qubits x = (E.evaluateOn x).procedure.qubits)
    (hCommand : ∀ depth x, E.SupportedKey x.lam depth P2.QuantumKeys.evalKey x.evalKey →
      let proc := (E.evaluateOn x).procedure
      ∀ step history, step ≤ proc.program.maxOperations false → history.length ≤ step →
        command (description x, step, history) = proc.program.command id step history) :
    E.EvalEfficient := by
  obtain ⟨_, _, htb, _, hb⟩ := hBuilder.exists_bounds
  obtain ⟨B, hB⟩ := htb.exists_polynomial_le
  exact evalEfficient_of_machines E qubits description command hb
    ⟨B, fun _ x _ => (hB (encQuantumEvalInput x).length).2⟩ hController hOperations hQubits hCommand

end LevelledHE.Lib.GLevelled
end
