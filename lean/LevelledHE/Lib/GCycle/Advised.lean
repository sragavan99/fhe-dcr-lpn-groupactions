module

public import LevelledHE.Lib.GCycle.Layout
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

@[expose] public section

namespace LevelledHE.Lib.GCycle

open P2 Cslib Cslib.Probability Cslib.Quantum Cslib.Quantum.Reversible
open Cslib.Circuits.Boolean

def samplerScratch {input coins output : ℕ} (C : BooleanSampler input coins output) : ℕ :=
  coins + C.size + 1

theorem samplerOutputStart_eq {input coins output : ℕ} (C : BooleanSampler input coins output) :
    samplerOutputStart (input + coins) C.code = input + samplerScratch C := by
  unfold samplerOutputStart samplerZero samplerScratch
  rw [Circuits.Circuit.length_code_fst]
  omega

theorem samplerWidth_eq {input coins output : ℕ} (C : BooleanSampler input coins output) :
    samplerWidth (input + coins) C.code = input + samplerScratch C + output := by
  rw [samplerWidth_circuit]
  unfold samplerScratch
  omega

theorem samplerWidth_le {input coins output : ℕ} (A : QuantumTest)
    (C : BooleanSampler input coins output) (h : output ≤ A.inputQubits) :
    samplerWidth (input + coins) C.code ≤ input + samplerScratch C + A.inputQubits := by
  rw [samplerWidth_eq]
  omega

def advisedSampler {input coins output : ℕ} (A : QuantumTest) (C : BooleanSampler input coins output)
    (h : output ≤ A.inputQubits) : QuantumTest :=
  appendPlacedTest A input (samplerScratch C + A.inputQubits + A.workQubits)
    (placeCircuit (samplerCircuit C) (prefixWires A input (samplerScratch C) (samplerWidth_le A C h)))
    (suffixWires A input (samplerScratch C))

theorem advisedSampler_inputQubits {input coins output : ℕ} (A : QuantumTest)
    (C : BooleanSampler input coins output) (h : output ≤ A.inputQubits) :
    (advisedSampler A C h).inputQubits = input := rfl

theorem advisedSampler_runsOnce {input coins output : ℕ} (A : QuantumTest)
    (C : BooleanSampler input coins output) (h : output ≤ A.inputQubits) :
    (advisedSampler A C h).RunsOnce A := by
  apply appendPlacedTest_runsOnce
  · intro i hi
    exact suffixWires_advice A input (samplerScratch C) i
  · exact suffixWires_ge A input (samplerScratch C)
  · exact placedPrep_no_suffix_advice_work A input (samplerScratch C) _ _

theorem advisedSampler_size {input coins output : ℕ} (A : QuantumTest)
    (C : BooleanSampler input coins output) (h : output ≤ A.inputQubits) :
    (advisedSampler A C h).size ≤
      A.size + (input + samplerScratch C + (2 * coins + 34 * (3 * C.size + output))) := by
  unfold advisedSampler
  have hs := appendPlacedTest_size A input (samplerScratch C + A.inputQubits + A.workQubits)
    (placeCircuit (samplerCircuit C) (prefixWires A input (samplerScratch C) (samplerWidth_le A C h)))
    (suffixWires A input (samplerScratch C))
  simp only [placeCircuit_steps, List.length_map, QuantumTest.qubits] at hs
  have hsteps := samplerCircuit_length_le C
  omega

def samplerInputWord (input : ℕ) (word : List Bool) : QWord input :=
  fun i => word[i.val]?.getD false

def samplerView {input coins output : ℕ} (C : BooleanSampler input coins output)
    (word : List Bool) (r : QWord coins) : List Bool :=
  List.ofFn (C.eval interpretation (Fin.append (samplerInputWord input word) r))

private theorem placedInput_word {input coins output : ℕ} (A : QuantumTest)
    (C : BooleanSampler input coins output) (h : output ≤ A.inputQubits) (word : List Bool) :
    glue (prefixWires A input (samplerScratch C) (samplerWidth_le A C h))
        (inputState _ (List.ofFn (samplerInputWord input word))) (fun _ => false) =
      testClassicalWord (advisedSampler A C h) word := by
  let wires := prefixWires A input (samplerScratch C) (samplerWidth_le A C h)
  funext j
  have hwidth := samplerWidth_eq C
  by_cases hj : ∃ i, wires i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [glue_apply_emb]
    change inputState _ (List.ofFn (samplerInputWord input word)) i =
      (if (wires i).val < input then word[(wires i).val]?.getD false else false)
    rw [prefixWires_val]
    by_cases hi : i.val < input
    · simp [hi, inputState, samplerInputWord, List.getD_eq_getElem?_getD]
    · have hlarge : ¬ i.val + A.adviceQubits < input := by omega
      simp only [ite_eq_right hi, ite_eq_right hlarge, inputState]
      exact List.getD_eq_default _ _ (by simpa only [List.length_ofFn] using Nat.le_of_not_gt hi)
  · rw [glue_of_not _ _ _ (forall_not_of_not_exists hj)]
    change false = (if j.val < input then word[j.val]?.getD false else false)
    have hnot : ¬ j.val < input := by
      intro hj'
      let i : Fin (samplerWidth (input + coins) C.code) := ⟨j.val, by omega⟩
      refine hj ⟨i, Fin.ext ?_⟩
      rw [prefixWires_val, ite_eq_left hj']
    rw [ite_eq_right hnot]

private theorem samplerAdvice_eq {input coins output : ℕ} (A : QuantumTest)
    (C : BooleanSampler input coins output) (h : output ≤ A.inputQubits) :
    testAdviceWires (advisedSampler A C h) =
      (testAdviceWires A).trans (suffixWires A input (samplerScratch C)) := by
  ext i
  rw [testAdviceWires_val]
  exact (suffixWires_advice A input (samplerScratch C) i).symm

private theorem advisedSampler_initial {input coins output : ℕ} (A : QuantumTest)
    (C : BooleanSampler input coins output) (h : output ≤ A.inputQubits) (word : List Bool) :
    let wires := prefixWires A input (samplerScratch C) (samplerWidth_le A C h)
    ((advisedSampler A C h).initialState word).tensor (Density.basis ()) =
      liftDensity wires (Density.basis (inputState _ (List.ofFn (samplerInputWord input word)), ()))
        (advisedDensity (prefixOutsideAdvice A input (samplerScratch C) (samplerWidth_le A C h))
          A.advice (fun _ => false)) := by
  intro wires
  rw [initialState_advisedDensity]
  erw [liftDensity_basis_advised wires _ A.advice _ (fun _ => false)]
  erw [prefixOutsideAdvice_trans, placedInput_word, samplerAdvice_eq]
  rfl

private theorem placedOutput_word {input coins output : ℕ} (A : QuantumTest)
    (C : BooleanSampler input coins output) (h : output ≤ A.inputQubits)
    (word : List Bool) (r : QWord coins) (j : OffWires (testAdviceWires A)) :
    let prepWires := prefixWires A input (samplerScratch C) (samplerWidth_le A C h)
    let suffix := suffixWires A input (samplerScratch C)
    let x := samplerState C (samplerInputWord input word) r
    glue prepWires x (fun _ => false) (suffix j.val) =
      testClassicalWord A (samplerView C word r) j.val := by
  intro prepWires suffix x
  have hwidth := samplerWidth_eq C
  have hstart := samplerOutputStart_eq C
  by_cases hj : j.val.val < A.inputQubits
  · rw [testClassicalWord, ite_eq_left hj]
    by_cases ho : j.val.val < output
    · let i : Fin (samplerWidth (input + coins) C.code) :=
        ⟨input + samplerScratch C + j.val.val, by omega⟩
      have heq : prepWires i = suffix j.val := by
        apply Fin.ext
        rw [prefixWires_val, suffixWires_val, ite_eq_left hj]
        split <;> (dsimp only [i] at *; omega)
      rw [← heq, glue_apply_emb]
      have hread := congrFun (samplerState_readout C (samplerInputWord input word) r) ⟨j.val.val, ho⟩
      change readBit x (samplerOutputStart (input + coins) C.code + j.val.val) = _ at hread
      rw [hstart, readBit_of_lt _ (by omega)] at hread
      simpa [samplerView, List.getElem?_ofFn, ho, i] using hread
    · have hoff (i : Fin (samplerWidth (input + coins) C.code)) : prepWires i ≠ suffix j.val := by
        intro heq
        have hv := congrArg Fin.val heq
        have hi := i.isLt
        rw [prefixWires_val, suffixWires_val, ite_eq_left hj] at hv
        split at hv <;> omega
      rw [glue_of_not _ _ _ hoff]
      have hne : (samplerView C word r).length ≤ j.val.val := by
        simpa only [samplerView, List.length_ofFn] using Nat.le_of_not_gt ho
      simp [List.getElem?_eq_none hne]
  · have hoff (i : Fin (samplerWidth (input + coins) C.code)) : prepWires i ≠ suffix j.val :=
      fun heq => prefixWires_disjoint_suffix A input (samplerScratch C) _ i j.val
        (Nat.le_of_not_gt hj) (congrArg Fin.val heq)
    rw [glue_of_not _ _ _ hoff, testClassicalWord, ite_eq_right hj]

private theorem advisedSampler_post {input coins output : ℕ} (A : QuantumTest)
    (C : BooleanSampler input coins output) (h : output ≤ A.inputQubits)
    (word : List Bool) (r : QWord coins) :
    let prepWires := prefixWires A input (samplerScratch C) (samplerWidth_le A C h)
    let suffix := suffixWires A input (samplerScratch C)
    let x := samplerState C (samplerInputWord input word) r
    let global := glue prepWires x (fun _ => false)
    liftDensity prepWires (Density.basis (x, ()))
        (advisedDensity (prefixOutsideAdvice A input (samplerScratch C) (samplerWidth_le A C h))
          A.advice (fun _ => false)) =
      liftDensity suffix ((A.initialState (samplerView C word r)).tensor (Density.basis ()))
        (Density.basis (fun j : OffWires suffix => global j.val)) := by
  intro prepWires suffix x global
  erw [liftDensity_basis_advised prepWires _ A.advice x (fun _ => false)]
  erw [prefixOutsideAdvice_trans, initialState_advisedDensity]
  erw [advisedDensity_word_congr _ A.advice (y := global ∘ suffix)
    (fun j => (placedOutput_word A C h word r j).symm)]
  erw [liftDensity_advised_basis suffix (testAdviceWires A) A.advice global]

/-- Run an advised test after evaluating a Boolean circuit on the challenge and fair coins. -/
theorem advisedSampler_run {input coins output : ℕ} (A : QuantumTest)
    (C : BooleanSampler input coins output) (h : output ≤ A.inputQubits) (word : List Bool) :
    (advisedSampler A C h).run word =
      (PMF.uniformOfFintype (QWord coins)).bind (fun r => A.run (samplerView C word r)) := by
  let prepWires := prefixWires A input (samplerScratch C) (samplerWidth_le A C h)
  let suffix := suffixWires A input (samplerScratch C)
  let history (r : QWord coins) :=
    (List.ofFn r).flatMap (fun b => [none, some b]) ++ List.replicate (classicalOps
      (samplerClassicalCodes (input + coins) C.code) (isClassical_samplerClassicalCodes _ _)).length none
  let outside (r : QWord coins) : Density (OutsideWires suffix) :=
    Density.basis (fun j => glue prepWires (samplerState C (samplerInputWord input word) r)
      (fun _ => false) j.val)
  refine appendPlacedTest_run_of_map A input _ (placeCircuit (samplerCircuit C) prepWires) suffix
    word _ history (samplerView C word) outside ?_
  erw [advisedSampler_initial A C h word]
  rw [placeCircuit_run, samplerCircuit_run, PMF.map_comp]
  congr 1
  funext r
  exact Prod.ext rfl (advisedSampler_post A C h word r)

theorem ofFn_samplerInputWord_of_length {input : ℕ} {word : List Bool}
    (hword : word.length = input) : List.ofFn (samplerInputWord input word) = word := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, hword]
  · intro i hi hj
    simp [samplerInputWord, List.getElem?_eq_getElem hj]

theorem quantumTest_run_take_input (A : QuantumTest) (word : List Bool) :
    A.run (word.take A.inputQubits) = A.run word := by
  have heq : A.initialState (word.take A.inputQubits) = A.initialState word := by
    have hbits : (fun i : Fin A.inputQubits => (word.take A.inputQubits)[i.val]?.getD false) =
        (fun i : Fin A.inputQubits => word[i.val]?.getD false) := by
      funext i
      simp [i.isLt]
    simp only [QuantumTest.initialState, hbits]
  unfold QuantumTest.run
  rw [heq]

theorem advisedSampler_poly (A : QuantumTest.Family) (input coins output : ℕ → ℕ)
    (C : ∀ lam, BooleanSampler (input lam) (coins lam) (output lam))
    (h : ∀ lam, output lam ≤ (A lam).inputQubits) (hA : QuantumTest.PolynomialSize A)
    (hi : PolynomiallyBounded input) (hc : PolynomiallyBounded coins)
    (ho : PolynomiallyBounded output) (hs : PolynomiallyBounded (fun lam => (C lam).size)) :
    QuantumTest.PolynomialSize (fun lam => advisedSampler (A lam) (C lam) (h lam)) := by
  have hW : PolynomiallyBounded (fun lam => samplerScratch (C lam)) :=
    (hc.add hs).add (PolynomiallyBounded.const 1)
  have hSteps : PolynomiallyBounded (fun lam => 2 * coins lam + 34 * (3 * (C lam).size + output lam)) :=
    ((PolynomiallyBounded.const 2).mul hc).add
      ((PolynomiallyBounded.const 34).mul (((PolynomiallyBounded.const 3).mul hs).add ho))
  change PolynomiallyBounded fun lam => (advisedSampler (A lam) (C lam) (h lam)).size
  exact (hA.add ((hi.add hW).add hSteps)).mono_of_le fun lam => by
    have hsize := advisedSampler_size (A lam) (C lam) (h lam)
    omega

end LevelledHE.Lib.GCycle

end
