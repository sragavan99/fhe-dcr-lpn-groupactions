module

public import LevelledHE.Lib.GCycle.Classical

@[expose] public section

namespace LevelledHE.Lib.GCycle

open Cslib Cslib.Probability Cslib.Quantum Cslib.Quantum.Reversible
open Cslib.Circuits.Boolean
open P2

abbrev BooleanSampler (input coins output : ℕ) := Circuits.Circuit signature (input + coins) output

theorem samplerInput_le_width {input coins output : ℕ} (C : BooleanSampler input coins output) :
    input + coins ≤ samplerWidth (input + coins) C.code := by
  rw [samplerWidth_circuit]
  omega

/-- Active input and output positions follow the reversible Boolean sampler's layout. -/
def samplerCoins {input coins output : ℕ} (C : BooleanSampler input coins output) :=
  blockEmb (m := coins) input (samplerInput_le_width C)

def samplerOps {input coins output : ℕ} (C : BooleanSampler input coins output) :
    List (BoundedElementaryOp (samplerWidth (input + coins) C.code)) :=
  fairCoinsOps (samplerCoins C) ++
    classicalOps (samplerClassicalCodes (input + coins) C.code)
      (isClassical_samplerClassicalCodes _ _)

def samplerCircuit {input coins output : ℕ} (C : BooleanSampler input coins output) :
    QuantumCircuit (samplerWidth (input + coins) C.code) :=
  unconditionalCircuit (samplerOps C)

theorem samplerCircuit_length_le {input coins output : ℕ} (C : BooleanSampler input coins output) :
    (samplerCircuit C).steps.length ≤ 2 * coins + 34 * (3 * C.size + output) := by
  simp only [samplerCircuit, unconditionalCircuit, List.length_map, samplerOps, List.length_append,
    fairCoinsOps_length, Nat.add_le_add_iff_left]
  apply (classicalOps_length_le _ _).trans (Nat.mul_le_mul_left _ ?_)
  have h := length_samplerCodes_le (input + coins) C.code
  rw [length_samplerCodes, Circuits.Circuit.length_code_fst] at h
  have hOut : C.code.2.length = output := by simp [Circuits.Circuit.code]
  rw [hOut] at h
  simp only [samplerClassicalCodes, List.length_append, length_outputCopyCodes, hOut]
  omega

def samplerState {input coins output : ℕ} (C : BooleanSampler input coins output)
    (x : QWord input) (r : QWord coins) : QWord (samplerWidth (input + coins) C.code) :=
  GateCode.classicalRun (samplerClassicalCodes (input + coins) C.code)
    (inputState _ (List.ofFn (Fin.append x r)))

/-- Every coin branch of the sampler is pure and carries the typed Boolean circuit output. -/
theorem samplerCircuit_run {input coins output : ℕ} (C : BooleanSampler input coins output)
    (x : QWord input) :
    (samplerCircuit C).run (Density.basis (inputState _ (List.ofFn x), ())) =
      (PMF.uniformOfFintype (QWord coins)).map (fun r =>
        ((List.ofFn r).flatMap (fun b => [none, some b]) ++
          List.replicate (classicalOps
            (samplerClassicalCodes (input + coins) C.code)
            (isClassical_samplerClassicalCodes _ _)).length none,
          Density.basis (samplerState C x r, ()))) := by
  rw [samplerCircuit, unconditionalCircuit_run, samplerOps, runUnconditional_append,
    runUnconditional_fairCoins]
  · rw [PMF.map, runUnconditional_bind, PMF.map]
    congr 1
    funext r
    simp only [Function.comp_apply, List.nil_append]
    rw [runUnconditional_classicalOps, samplerState, List.ofFn_fin_append]
    rw [samplerCoins, glue_blockEmb_inputState _ _ List.length_ofFn]
  · intro i
    exact List.getD_eq_default _ _ (by
      simp only [samplerCoins, blockEmb_apply_val, List.length_ofFn]
      omega)

theorem samplerState_readout {input coins output : ℕ} (C : BooleanSampler input coins output)
    (x : QWord input) (r : QWord coins) :
    samplerReadout C (samplerState C x r) = C.eval interpretation (Fin.append x r) :=
  samplerReadout_classicalRun C (Fin.append x r)

end LevelledHE.Lib.GCycle

end
