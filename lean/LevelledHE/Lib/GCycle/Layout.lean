module

public import LevelledHE.Lib.GCycle.Register

@[expose] public section

namespace LevelledHE.Lib.GCycle

open P2 Cslib Cslib.Probability Cslib.Quantum

/-- The preprocessing register skips the advice block. Its final active wires land
in the first inputs of the appended test. -/
def prefixWires (A : QuantumTest) (input scratch : ℕ) {active : ℕ}
    (h : active ≤ input + scratch + A.inputQubits) :
    Fin active ↪ Fin (input + A.adviceQubits + (scratch + A.inputQubits + A.workQubits)) :=
  ⟨fun i => ⟨if i.val < input then i.val else i.val + A.adviceQubits, by
    have := i.isLt
    split <;> omega⟩,
    fun i j h => by
      apply Fin.ext
      have hh := congrArg Fin.val h
      dsimp only at hh
      split at hh <;> split at hh <;> omega⟩

theorem prefixWires_val (A : QuantumTest) (input scratch : ℕ) {active : ℕ}
    (h : active ≤ input + scratch + A.inputQubits) (i : Fin active) :
    (prefixWires A input scratch h i).val =
      if i.val < input then i.val else i.val + A.adviceQubits := rfl

/-- Place the suffix inputs after the sampler scratch space. Keep the advice on its
allocated wires and the work block at the end. -/
def suffixWires (A : QuantumTest) (input scratch : ℕ) :
    Fin A.qubits ↪ Fin (input + A.adviceQubits + (scratch + A.inputQubits + A.workQubits)) :=
  ⟨fun i => ⟨if i.val < A.inputQubits then input + A.adviceQubits + scratch + i.val
    else if i.val < A.inputQubits + A.adviceQubits then input + (i.val - A.inputQubits)
    else input + scratch + i.val, by
      have := i.isLt
      unfold QuantumTest.qubits at this
      split
      · omega
      · split <;> omega⟩,
    fun i j h => by
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      unfold QuantumTest.qubits at hi hj
      have hh := congrArg Fin.val h
      dsimp only at hh
      split at hh <;> split at hh <;> repeat' first | omega | split at hh⟩

theorem suffixWires_val (A : QuantumTest) (input scratch : ℕ) (i : Fin A.qubits) :
    (suffixWires A input scratch i).val =
      if i.val < A.inputQubits then input + A.adviceQubits + scratch + i.val
      else if i.val < A.inputQubits + A.adviceQubits then input + (i.val - A.inputQubits)
      else input + scratch + i.val := rfl

theorem suffixWires_advice (A : QuantumTest) (input scratch : ℕ) (i : Fin A.adviceQubits) :
    (suffixWires A input scratch (testAdviceWires A i)).val = input + i.val := by
  rw [suffixWires_val, testAdviceWires_val]
  have hi := i.isLt
  split
  · omega
  · split <;> omega

theorem suffixWires_ge (A : QuantumTest) (input scratch : ℕ) (i : Fin A.qubits) :
    input ≤ (suffixWires A input scratch i).val := by
  rw [suffixWires_val]
  split
  · omega
  · split <;> omega

theorem prefixWires_disjoint_suffix (A : QuantumTest) (input scratch : ℕ) {active : ℕ}
    (h : active ≤ input + scratch + A.inputQubits)
    (i : Fin active) (j : Fin A.qubits) (hj : A.inputQubits ≤ j.val) :
    (prefixWires A input scratch h i).val ≠ (suffixWires A input scratch j).val := by
  rw [prefixWires_val, suffixWires_val, ite_eq_right (Nat.not_lt.mpr hj)]
  have hi := i.isLt
  split <;> split <;> omega

def prefixOutsideAdvice (A : QuantumTest) (input scratch : ℕ) {active : ℕ}
    (h : active ≤ input + scratch + A.inputQubits) :
    Fin A.adviceQubits ↪ OffWires (prefixWires A input scratch h) :=
  ⟨fun i => ⟨suffixWires A input scratch (testAdviceWires A i), by
    rintro ⟨j, hj⟩
    exact prefixWires_disjoint_suffix A input scratch h j (testAdviceWires A i)
      (by rw [testAdviceWires_val]; omega) (congrArg Fin.val hj)⟩,
    fun i j h => (testAdviceWires A).injective ((suffixWires A input scratch).injective
      (congrArg Subtype.val h))⟩

theorem prefixOutsideAdvice_trans (A : QuantumTest) (input scratch : ℕ) {active : ℕ}
    (h : active ≤ input + scratch + A.inputQubits) :
    (prefixOutsideAdvice A input scratch h).trans (offWireEmbedding (prefixWires A input scratch h)) =
      (testAdviceWires A).trans (suffixWires A input scratch) := rfl

theorem placedStep_mem_wires {n m : ℕ} (wires : Fin n ↪ Fin m) (j : ℕ)
    (step : QuantumStep) (valid : step.2.WellFormed n)
    (h : j ∈ (step.place (placedWireNumber wires) 0).2.wireNumbers) :
    ∃ i : Fin n, j = (wires i).val := by
  obtain ⟨control, op⟩ := step
  cases op with
  | measure target =>
    change target < n at valid
    simp only [QuantumStep.place, ElementaryOp.wireNumbers, List.mem_singleton] at h
    exact ⟨⟨target, valid⟩, h.trans (by simp [placedWireNumber, valid])⟩
  | gate g =>
    cases g with
    | h target =>
      change target < n at valid
      simp only [QuantumStep.place, ElementaryOp.wireNumbers, List.mem_singleton] at h
      exact ⟨⟨target, valid⟩, h.trans (by simp [placedWireNumber, valid])⟩
    | t target =>
      change target < n at valid
      simp only [QuantumStep.place, ElementaryOp.wireNumbers, List.mem_singleton] at h
      exact ⟨⟨target, valid⟩, h.trans (by simp [placedWireNumber, valid])⟩
    | cnot source target =>
      simp only [QuantumStep.place, ElementaryOp.wireNumbers, List.mem_cons, List.not_mem_nil, or_false] at h
      obtain h | h := h
      · exact ⟨⟨source, valid.1⟩, h.trans (by simp [placedWireNumber, valid.1])⟩
      · exact ⟨⟨target, valid.2.1⟩, h.trans (by simp [placedWireNumber, valid.2.1])⟩

theorem placedPrep_no_suffix_advice_work (A : QuantumTest) (input scratch : ℕ) {active : ℕ}
    (h : active ≤ input + scratch + A.inputQubits) (prep : QuantumCircuit active) :
    ∀ step ∈ (placeCircuit prep (prefixWires A input scratch h)).steps,
      ∀ wire ∈ step.2.wireNumbers, ∀ j : Fin A.qubits, A.inputQubits ≤ j.val →
        wire ≠ (suffixWires A input scratch j).val := by
  intro step hstep wire hwire j hj
  rw [placeCircuit_steps, List.mem_map] at hstep
  obtain ⟨src, hsrc, rfl⟩ := hstep
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hsrc
  obtain ⟨i, rfl⟩ := placedStep_mem_wires _ wire _ (prep.valid_op ⟨k, hk⟩) hwire
  exact prefixWires_disjoint_suffix A input scratch h i j hj

end LevelledHE.Lib.GCycle

end
