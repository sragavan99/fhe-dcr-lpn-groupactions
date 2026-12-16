module

public import LevelledHE.Lib.GCycle.Advised
public import LevelledHE.Lib.GInfraAlt.SamplerCircuit
public import LevelledHE.Defs.P2.Scheme

@[expose] public section

namespace LevelledHE.Lib.GSecurity

open Cslib Cslib.Probability Cslib.Complexity Encoding
open LevelledHE.P2 (QuantumTest)
open LevelledHE.Lib.GCycle
open LevelledHE.Lib.GInfraAlt (uniformCircuitOutputs_eq_map_eval)

private theorem run_delimit_eq_padInput (A : QuantumTest) (word : List Bool) :
    A.run (delimit word) = A.run (QuantumTest.padInput A.inputQubits word) := by
  suffices heq : (fun i : Fin A.inputQubits => (delimit word)[i.val]?.getD false) =
      (fun i : Fin A.inputQubits => (QuantumTest.padInput A.inputQubits word)[i.val]?.getD false) by
    unfold QuantumTest.run QuantumTest.initialState
    rw [heq]
  funext i
  unfold QuantumTest.padInput
  by_cases hi : i.val < (delimit word).length
  · rw [List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hi),
      List.getElem?_eq_none (Nat.le_of_not_gt hi), List.getElem?_replicate]
    split <;> rfl

/-- A Boolean sampler for delimited words followed by one advised execution realizes the
same acceptance law as running the adversary on the sampler's padded output. -/
theorem advisedSampler_run_of_law {input coins output : ℕ} (A : QuantumTest)
    (C : BooleanSampler input coins output) (h : output ≤ A.inputQubits)
    (word : List Bool) (hw : word.length = input) (law : PMF (List Bool))
    (hc : (BitString.uniformList coins).map
      (fun tape => evalCircuitOutputs C.code (word ++ tape)) = law.map delimit) :
    (advisedSampler A C h).run word =
      law.bind (fun out => A.run (QuantumTest.padInput A.inputQubits out)) := by
  have hword : List.ofFn (samplerInputWord input word) = word := by
    apply List.ext_getElem (by rw [List.length_ofFn, hw])
    intro i hi hi'
    simp only [List.getElem_ofFn, samplerInputWord, List.getElem?_eq_getElem hi', Option.getD_some]
  rw [advisedSampler_run]
  change (PMF.uniformOfFintype (Fin coins → Bool)).bind (A.run ∘ samplerView C word) = _
  rw [← PMF.bind_map]
  change ((PMF.uniformOfFintype (Fin coins → Bool)).map
      (fun r => List.ofFn (C.eval Circuits.Boolean.interpretation
        (Fin.append (samplerInputWord input word) r)))).bind A.run = _
  rw [← uniformCircuitOutputs_eq_map_eval C (samplerInputWord input word), hword, hc,
    PMF.bind_map]
  exact congrArg law.bind (funext (run_delimit_eq_padInput A))

end LevelledHE.Lib.GSecurity

end
