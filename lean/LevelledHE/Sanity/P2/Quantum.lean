module

public import LevelledHE.Defs.P2.Quantum

/-!
# Sanity checks for the quantum model

Two CNOTs carry a true advice bit through a fresh work qubit to a classical input qubit.
Measurements check the input and advice bits in the requested order. A separate check
reads a Hadamard entry and the T phase on `|1⟩`.
-/

@[expose] public section

namespace LevelledHE.Sanity.P2.Quantum

open LevelledHE.P2 Cslib Cslib.Crypto Cslib.Quantum Matrix
open scoped ENNReal Kronecker NNReal

section Basis

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem basis_entry (x i j : ι) :
    (Density.basis x).val i j = if i = x ∧ j = x then 1 else 0 := by
  by_cases hi : i = x <;> by_cases hj : j = x <;> simp [Density.basis, hi, hj]

theorem tensor_basis (x : ι) (y : κ) :
    (Density.basis x).tensor (Density.basis y) = Density.basis (x, y) := by
  apply Subtype.ext
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Density.tensor, kronecker_apply, basis_entry, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem reindex_basis (x : ι) (e : κ ≃ ι) :
    (Density.basis x).reindex e = Density.basis (e.symm x) := by
  apply Subtype.ext
  ext i j
  simp only [Density.reindex, submatrix_apply, basis_entry, Equiv.eq_symm_apply]

/-- A unitary sends a basis density to the outer product of the corresponding column. -/
theorem apply_basis_entry (U : unitaryGroup ι ℂ) (x i j : ι) :
    ((Density.basis x).applyUnitary U).val i j = U.val i x * star (U.val j x) := by
  have left (k : ι) :
      (U.val * (Density.basis x).val) i k = if k = x then U.val i x else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : k = x <;> simp [basis_entry, h]
  change (U.val * (Density.basis x).val * star U.val) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · simp [left, Matrix.star_apply]
  · intro k _ hk
    simp [left, hk]
  · simp

example : ((Density.basis true).tensor (Density.basis false)).discardFirst =
    Density.basis false := by
  apply Subtype.ext
  ext i j
  simp [Density.discardFirst, Density.tensor, partialTraceLeft_kronecker,
    (Density.basis true).property.trace_eq_one]

example : ((Density.basis true).tensor (Density.basis false)).discardSecond =
    Density.basis true := by
  apply Subtype.ext
  ext i j
  simp [Density.discardSecond, Density.tensor, partialTraceRight_kronecker,
    (Density.basis false).property.trace_eq_one]

theorem apply_basis (U : unitaryGroup ι ℂ) (x y : ι)
    (column : ∀ z, U.val z x = if z = y then 1 else 0) :
    (Density.basis x).applyUnitary U = Density.basis y := by
  have left (i j : ι) :
      (U.val * (Density.basis x).val) i j = if j = x then U.val i x else 0 := by
    rw [Matrix.mul_apply]
    by_cases hj : j = x <;> simp [basis_entry, hj]
  apply Subtype.ext
  ext i j
  change (U.val * (Density.basis x).val * star U.val) i j = _
  rw [Matrix.mul_apply]
  simp only [left, Matrix.star_apply, basis_entry]
  rw [Finset.sum_eq_single x]
  · simp [column]
    split_ifs <;> simp_all
  · intro z hz hzx
    simp [hzx]
  · simp

set_option backward.isDefEq.respectTransparency false in
theorem measure_basis {A : Type*} [DecidableEq A] (f : ι → A) (x : ι) :
    (Density.basis x).measure f = PMF.pure (f x, Density.basis x) := by
  have hbasis : POVM.basis.measureDensity (Density.basis x).val
      (Density.basis x).property = PMF.pure x := by
    ext i
    simp only [POVM.measureDensity_apply, POVM.densityProb_basis, basis_entry, and_self]
    by_cases hi : i = x <;> simp [hi]
  have hbranch : classicalDensityBranch f (f x) (Density.basis x).val = (Density.basis x).val := by
    ext i j
    simp only [classicalDensityBranch_apply, basis_entry]
    by_cases hi : i = x <;> by_cases hj : j = x <;> simp [hi, hj]
  have hnormalize : normalizeDensity (classicalDensityBranch f (f x) (Density.basis x).val)
      = (Density.basis x).val := by
    rw [hbranch]
    simpa [(Density.basis x).property.trace_eq_one] using
      trace_smul_normalizeDensity (Density.basis x).property.posSemidef
  have hlaw : (POVM.basis.measureDensity (Density.basis x).val
      (Density.basis x).property).map f = PMF.pure (f x) := by rw [hbasis, PMF.pure_map]
  apply PMF.ext
  intro p
  unfold Density.measure
  rw [PMF.bindOnSupport_apply, tsum_eq_single (f x)]
  · have hm : ((POVM.basis.measureDensity (Density.basis x).val
          (Density.basis x).property).map f) (f x) = 1 := by simp [hlaw]
    have hs : ((POVM.basis.measureDensity (Density.basis x).val
          (Density.basis x).property).map f) (f x) ≠ 0 := by rw [hm]; exact one_ne_zero
    rw [dite_eq_right hs, hm, one_mul]
    have hstate (h : IsDensityMatrix (normalizeDensity
        (classicalDensityBranch f (f x) (Density.basis x).val))) :
        (⟨_, h⟩ : Density ι) = Density.basis x := Subtype.ext hnormalize
    simp only [hstate]
  · intro a ha
    have hm : ((POVM.basis.measureDensity (Density.basis x).val
          (Density.basis x).property).map f) a = 0 := by simp [hlaw, ha]
    rw [dite_eq_left hm, mul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Identify a computational measurement from its unnormalized branches. -/
theorem measure_of_branches {A : Type*} [DecidableEq A]
    (state : Density ι) (readout : ι → A) (law : PMF A) (post : A → Density ι)
    (branches : ∀ a, classicalDensityBranch readout a state.val = (law a).toReal • (post a).val) :
    state.measure readout = law.map fun a => (a, post a) := by
  classical
  have hm a : ((POVM.basis.measureDensity state.val state.property).map readout) a = law a := by
    rw [map_measureDensity_basis_apply, branches, trace_smul, (post a).property.trace_eq_one]
    simp [ENNReal.ofReal_toReal (PMF.apply_ne_top law a)]
  ext p
  unfold Density.measure
  rw [PMF.bindOnSupport_apply, PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases hz : law a = 0
  · have hzero : ((POVM.basis.measureDensity state.val state.property).map readout) a = 0 := by
      rw [hm, hz]
    simp [hzero, hz]
  · have hnonzero : ((POVM.basis.measureDensity state.val state.property).map readout) a ≠ 0 := by
      rwa [hm]
    rw [dite_eq_right hnonzero, hm]
    have hnorm : normalizeDensity (classicalDensityBranch readout a state.val) = (post a).val := by
      rw [branches, normalizeDensity_smul (ENNReal.toReal_ne_zero.mpr ⟨hz, PMF.apply_ne_top law a⟩)]
      simpa only [(post a).property.trace_eq_one, Complex.one_re, one_smul] using
        trace_smul_normalizeDensity (post a).property.posSemidef
    have hstate (h : IsDensityMatrix (normalizeDensity (classicalDensityBranch readout a state.val))) :
        (⟨_, h⟩ : Density ι) = post a := Subtype.ext hnorm
    simp [hstate, PMF.pure_apply, mul_ite]

end Basis

section Circuit

abbrev word (a b c : Bool) : QWord 3 := ![a, b, c]

private theorem cnot_entry (y x : QWord 2) :
    (Gate.cnot : Matrix (QWord 2) (QWord 2) ℂ) y x =
      if y = Function.update x 1 (x 1 ^^ x 0) then 1 else 0 :=
  Gate.ofPerm_apply _ y x

private theorem word_eq (z t : QWord 3) :
    z = t ↔ z 0 = t 0 ∧ z 1 = t 1 ∧ z 2 = t 2 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

set_option backward.isDefEq.respectTransparency false in
private theorem cnot_advice_column (a : Bool) (z : QWord 3) :
    ((PaperGate.cnot 1 2).matrix (n := 3) (by
      simp [PaperGate.WellFormed] : (PaperGate.cnot 1 2).WellFormed 3)).val
      z (word a true false) = if z = word a true true then 1 else 0 := by
  simp only [PaperGate.matrix.eq_def]
  rw [place_apply, cnot_entry]
  simp only [Function.Embedding.coeFn_mk]
  have ho : (∀ j : Fin 3, (¬∃ i : Fin 2, ![⟨1, by decide⟩, ⟨2, by decide⟩] i = j) →
      z j = word a true false j) ↔ z 0 = a := by
    constructor
    · intro h
      apply h 0
      decide
    · intro h j
      fin_cases j
      · exact fun _ => h
      · exact fun hh => False.elim (hh ⟨0, rfl⟩)
      · exact fun hh => False.elim (hh ⟨1, rfl⟩)
  let wires : Fin 2 → Fin 3 := ![⟨1, by decide⟩, ⟨2, by decide⟩]
  have hon :
      z ∘ wires = Function.update (word a true false ∘ wires) 1
        ((word a true false ∘ wires) 1 ^^ (word a true false ∘ wires) 0) ↔
      z 1 = true ∧ z 2 = true := by
    simp [wires, funext_iff, Fin.forall_fin_two, Function.comp_def, word]
  have hfull : z = word a true true ↔ z 0 = a ∧ z 1 = true ∧ z 2 = true :=
    word_eq z _
  by_cases h0 : z 0 = a
  · rw [ite_eq_left (ho.mpr h0)]
    by_cases h12 : z 1 = true ∧ z 2 = true
    · rw [ite_eq_left (hon.mpr h12), ite_eq_left (hfull.mpr ⟨h0, h12⟩)]
    · rw [ite_eq_right (fun h => h12 (hon.mp h)), ite_eq_right (fun h => h12 (hfull.mp h).2)]
  · rw [ite_eq_right (fun h => h0 (ho.mp h)), ite_eq_right (fun h => h0 (hfull.mp h).1)]

set_option backward.isDefEq.respectTransparency false in
private theorem cnot_work_column (a : Bool) (z : QWord 3) :
    ((PaperGate.cnot 2 0).matrix (n := 3) (by
      simp [PaperGate.WellFormed] : (PaperGate.cnot 2 0).WellFormed 3)).val
      z (word a true true) = if z = word (!a) true true then 1 else 0 := by
  simp only [PaperGate.matrix.eq_def]
  rw [place_apply, cnot_entry]
  simp only [Function.Embedding.coeFn_mk]
  have ho : (∀ j : Fin 3, (¬∃ i : Fin 2, ![⟨2, by decide⟩, ⟨0, by decide⟩] i = j) →
      z j = word a true true j) ↔ z 1 = true := by
    constructor
    · intro h
      apply h 1
      decide
    · intro h j
      fin_cases j
      · exact fun hh => False.elim (hh ⟨1, rfl⟩)
      · exact fun _ => h
      · exact fun hh => False.elim (hh ⟨0, rfl⟩)
  let wires : Fin 2 → Fin 3 := ![⟨2, by decide⟩, ⟨0, by decide⟩]
  have hon :
      z ∘ wires = Function.update (word a true true ∘ wires) 1
        ((word a true true ∘ wires) 1 ^^ (word a true true ∘ wires) 0) ↔
      z 2 = true ∧ z 0 = !a := by
    cases a <;> simp [wires, funext_iff, Fin.forall_fin_two, Function.comp_def, word]
  have hfull : z = word (!a) true true ↔ z 0 = !a ∧ z 1 = true ∧ z 2 = true :=
    word_eq z _
  by_cases h1 : z 1 = true
  · rw [ite_eq_left (ho.mpr h1)]
    by_cases h20 : z 2 = true ∧ z 0 = !a
    · rw [ite_eq_left (hon.mpr h20), ite_eq_left (hfull.mpr ⟨h20.2, h1, h20.1⟩)]
    · rw [ite_eq_right (fun h => h20 (hon.mp h)), ite_eq_right (fun h => h20 ⟨(hfull.mp h).2.2, (hfull.mp h).1⟩)]
  · rw [ite_eq_right (fun h => h1 (ho.mp h)), ite_eq_right (fun h => h1 (hfull.mp h).2.1)]

private theorem apply_on_first {x y : QWord 3} (U : Gate 3)
    (column : ∀ z, U.val z x = if z = y then 1 else 0) :
    (Density.basis (x, ())).applyUnitary (onFirst U) = Density.basis (y, ()) := by
  apply apply_basis
  rintro ⟨z, ⟨⟩⟩
  simp [onFirst_apply, column]

def circuit : QuantumCircuit 3 where
  steps := [(none, .gate (.cnot 1 2)), (none, .gate (.cnot 2 0)),
    (none, .measure 0), (none, .measure 1)]
  valid_op i := by
    fin_cases i <;> simp [ElementaryOp.WellFormed, PaperGate.WellFormed]
  valid_control i _ _ := by fin_cases i <;> simp

def outputInput : circuit.Output := ⟨⟨2, by decide⟩, by decide⟩

def outputAdvice : circuit.Output := ⟨⟨3, by decide⟩, by decide⟩

noncomputable def test : QuantumTest where
  inputQubits := 1
  adviceQubits := 1
  workQubits := 1
  circuit := circuit
  advice := Density.basis (fun _ => true)
  output := outputInput

/-- The size includes the advice and work qubits and both output measurements. -/
theorem advised_size : test.size = 7 := rfl

example : test.size ≠ 6 := by rw [advised_size]; decide

private theorem initial (a : Bool) : test.initialState [a] = Density.basis (word a true false) := by
  unfold QuantumTest.initialState
  change ((((Density.basis (fun i : Fin 1 => [a][i.val]?.getD false)).tensor
    (Density.basis (fun _ : Fin 1 => true))).reindex (splitWord 1 1)).tensor
    (Density.basis (fun _ : Fin 1 => false))).reindex (splitWord 2 1) = _
  simp only [tensor_basis, reindex_basis]
  congr 1
  funext i
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem final_history (a : Bool) :
    circuit.run (Density.basis (word a true false, ())) =
      PMF.pure ([none, none, some (!a), some true], Density.basis (word (!a) true true, ())) := by
  have hindices : List.finRange circuit.steps.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := rfl
  let advance (law : PMF (List (Option Bool) × Density (QWord 3 × Unit)))
      (op : ElementaryOp) (valid : op.WellFormed 3) :=
    law.bind fun (history, state) =>
      (QuantumCircuit.runOp op valid state).map fun (outcome, state') =>
        (history ++ [outcome], state')
  rw [QuantumCircuit.run, hindices]
  change advance (advance (advance (advance (PMF.pure ([], Density.basis (word a true false, ())))
      (.gate (.cnot 1 2)) (by simp [ElementaryOp.WellFormed, PaperGate.WellFormed]))
      (.gate (.cnot 2 0)) (by simp [ElementaryOp.WellFormed, PaperGate.WellFormed]))
      (.measure 0) (by simp [ElementaryOp.WellFormed]))
      (.measure 1) (by simp [ElementaryOp.WellFormed]) = _
  simp [advance, QuantumCircuit.runOp, PMF.pure_map,
    apply_on_first _ (cnot_advice_column a), apply_on_first _ (cnot_work_column a), measure_basis]

/-- The outcome list follows the order of the designated measurements. -/
theorem ordered_outputs :
    circuit.outputLaw [outputAdvice, outputInput] (Density.basis (word true true false)) =
      PMF.pure [true, false] := by
  rw [QuantumCircuit.outputLaw, tensor_basis, final_history]
  simp only [PMF.pure_map]
  rfl

/-- A true advice bit flips the input through the work register. -/
theorem advised_output (a : Bool) : test.run [a] = PMF.pure (!a) := by
  rw [QuantumTest.run, initial]
  change (circuit.outputLaw [outputInput] _).map _ = _
  rw [QuantumCircuit.outputLaw, tensor_basis, final_history]
  simp only [PMF.pure_map]
  rfl

example : test.run [false] ≠ PMF.pure false := by
  rw [advised_output]
  intro h
  have hmass := congrArg (fun law : PMF Bool => law false) h
  simp at hmass

example : test.advantage (PMF.pure [true]) (PMF.pure [false]) = 1 := by
  simp [QuantumTest.advantage, Game.advantage, Game.succProbability, advised_output, PMF.pure_apply]

example : QuantumTest.PolynomialSize (fun _ => test) := by
  exact polynomiallyBounded_iff_le.mpr ⟨7, 0, fun n => by simp [advised_size]⟩

end Circuit

section Gates

set_option backward.isDefEq.respectTransparency false in
/-- A placed Hadamard only changes the basis bit at its chosen wire. -/
theorem hadamard_place_entry {n : ℕ} (wire : Fin n) (y x : QWord n) :
    ((PaperGate.h wire.val).matrix wire.isLt).val y x =
      if ∀ k, k ≠ wire → y k = x k then
        (if y wire && x wire then -1 else 1) * (↑((Real.sqrt 2)⁻¹) : ℂ)
      else 0 := by
  classical
  change (place (oneWire wire) Gate.hadamard : Matrix (QWord n) (QWord n) ℂ) y x = _
  rw [place_apply, Gate.hadamard_apply]
  simp [oneWire, ne_comm]

private abbrev one (b : Bool) : QWord 1 := fun _ => b

set_option backward.isDefEq.respectTransparency false in
example : ((PaperGate.h 0).matrix (n := 1) (by
    simp [PaperGate.WellFormed] : (PaperGate.h 0).WellFormed 1)).val
    (one true) (one true) = -(↑((Real.sqrt 2)⁻¹) : ℂ) := by
  simp only [PaperGate.matrix.eq_def]
  rw [place_apply, Gate.hadamard_apply]
  simp [one]

set_option backward.isDefEq.respectTransparency false in
example : ((PaperGate.t 0).matrix (n := 1) (by
    simp [PaperGate.WellFormed] : (PaperGate.t 0).WellFormed 1)).val
    (one true) (one true) = Complex.exp (Complex.I * (Real.pi / 4)) := by
  simp only [PaperGate.matrix.eq_def]
  rw [place_apply, Gate.phaseT_apply]
  simp [one]

end Gates

section Measurement

private noncomputable def fairBitLaw : PMF Bool :=
  PMF.ofFintype (fun _ => 1 / 2) (by rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)

private theorem fairBit_mass (b : Bool) : (fairBitLaw b).toReal = 1 / 2 := by
  norm_num [fairBitLaw, ENNReal.toReal_div]

set_option backward.isDefEq.respectTransparency false in
private theorem hadamard_zero_measurement {n : ℕ} (wire : Fin n) (x : QWord n) (zero : x wire = false) :
    ((Density.basis (x, ())).applyUnitary (onFirst ((PaperGate.h wire.val).matrix wire.isLt))).measure
      (fun z => z.1 wire) =
      fairBitLaw.map (fun bit => (bit, Density.basis (Function.update x wire bit, ()))) := by
  classical
  let U := onFirst (κ := Unit) ((PaperGate.h wire.val).matrix wire.isLt)
  let post (b : Bool) : QWord n × Unit := (Function.update x wire b, ())
  have column (z : QWord n × Unit) (b : Bool) (hb : z.1 wire = b) :
      U.val z (x, ()) = if z = post b then (↑((Real.sqrt 2)⁻¹) : ℂ) else 0 := by
    have agrees : (∀ k, k ≠ wire → z.1 k = x k) ↔ z = post b := by
      constructor
      · intro ho
        apply Prod.ext ?_ (Subsingleton.elim _ _)
        funext k
        by_cases hk : k = wire
        · subst k
          simpa [post] using hb
        · simpa [post, Function.update_of_ne hk] using ho k hk
      · rintro rfl k hk
        simp [post, Function.update_of_ne hk]
    have hr : z.2 = () := Subsingleton.elim _ _
    simp [U, onFirst_apply, hadamard_place_entry, agrees, hr, zero]
  have half : (↑((Real.sqrt 2)⁻¹) : ℂ) * star (↑((Real.sqrt 2)⁻¹) : ℂ) = 1 / 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  apply measure_of_branches
  intro b
  ext i j
  change classicalDensityBranch (fun z : QWord n × Unit => z.1 wire) b
    ((Density.basis (x, ())).applyUnitary U).val i j =
      ((fairBitLaw b).toReal • (Density.basis (post b)).val) i j
  rw [classicalDensityBranch_apply, Matrix.smul_apply, basis_entry]
  by_cases hread : i.1 wire = b ∧ j.1 wire = b
  · rw [ite_eq_left hread, apply_basis_entry, column i b hread.1, column j b hread.2, fairBit_mass]
    by_cases hi : i = post b
    · by_cases hj : j = post b
      · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left ⟨hi, hj⟩, half]
        norm_num [Complex.real_smul]
      · simp [hi, hj]
    · simp [hi]
  · have hpost : ¬ (i = post b ∧ j = post b) := by
      rintro ⟨rfl, rfl⟩
      exact hread (by simp [post])
    simp [hread, hpost]

private def guardedHadamard : QuantumCircuit 2 where
  steps := [(none, .measure 0), (some (0, true), .gate (.h 1)), (none, .measure 1)]
  valid_op i := by fin_cases i <;> simp [ElementaryOp.WellFormed, PaperGate.WellFormed]
  valid_control i wire b h := by
    fin_cases i
    · contradiction
    · change some (0, true) = some (wire, b) at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by decide, rfl⟩
    · contradiction

private def repeatedMeasurement : QuantumCircuit 1 where
  steps := [(none, .gate (.h 0)), (none, .measure 0), (none, .measure 0)]
  valid_op i := by fin_cases i <;> simp [ElementaryOp.WellFormed, PaperGate.WellFormed]
  valid_control i _ _ := by fin_cases i <;> simp

private noncomputable def runStep {n : ℕ} (law : PMF (List (Option Bool) × Density (QWord n × Unit)))
    (step : QuantumStep) (valid : step.2.WellFormed n) :
    PMF (List (Option Bool) × Density (QWord n × Unit)) :=
  law.bind fun (history, state) =>
    if step.enabled history then
      (QuantumCircuit.runOp step.2 valid state).map fun (outcome, post) => (history ++ [outcome], post)
    else PMF.pure (history ++ [none], state)

private noncomputable def measurementLaw {n : ℕ} (circuit : QuantumCircuit n) (x : QWord n) :
    PMF (List Bool) := (circuit.run (Density.basis (x, ()))).map fun (history, _) => history.filterMap id

/-- A measured control disables H on `|00⟩` and enables H on `|10⟩`. -/
private theorem guarded_circuit_output :
    measurementLaw guardedHadamard ![false, false] = PMF.pure [false, false] ∧
    measurementLaw guardedHadamard ![true, false] = fairBitLaw.map (fun b => [true, b]) := by
  have law (a : Bool) : measurementLaw guardedHadamard ![a, false] =
      if a then fairBitLaw.map (fun b => [true, b]) else PMF.pure [false, false] := by
    have indices : List.finRange guardedHadamard.steps.length =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
    rw [measurementLaw, QuantumCircuit.run, indices]
    change (runStep (runStep (runStep (PMF.pure ([], Density.basis ((![a, false] : QWord 2), ())))
      (none, .measure 0) (by simp [ElementaryOp.WellFormed])) (some (0, true), .gate (.h 1))
      (by simp [ElementaryOp.WellFormed, PaperGate.WellFormed])) (none, .measure 1)
      (by simp [ElementaryOp.WellFormed])).map _ = _
    cases a <;> simp [runStep, QuantumStep.enabled, QuantumCircuit.runOp, measure_basis,
      PMF.pure_map, PMF.map_comp, Function.comp_def]
    have measured : ((Density.basis ((![true, false] : QWord 2), ())).applyUnitary
        (onFirst ((PaperGate.h 1).matrix (by simp [PaperGate.WellFormed])))).measure
        (fun x => x.1 (1 : Fin 2)) = _ := hadamard_zero_measurement (1 : Fin 2) ![true, false] rfl
    rw [measured, PMF.map_comp]
    rfl
  exact ⟨law false, law true⟩

/-- H followed by two measurements of the same qubit puts mass one half on each of
`[false, false]` and `[true, true]`. -/
private theorem repeated_measurement_output :
    measurementLaw repeatedMeasurement ![false] = fairBitLaw.map (fun b => [b, b]) := by
  have indices : List.finRange repeatedMeasurement.steps.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
  rw [measurementLaw, QuantumCircuit.run, indices]
  change (runStep (runStep (runStep (PMF.pure ([], Density.basis ((![false] : QWord 1), ())))
    (none, .gate (.h 0)) (by simp [ElementaryOp.WellFormed, PaperGate.WellFormed]))
    (none, .measure 0) (by simp [ElementaryOp.WellFormed]))
    (none, .measure 0) (by simp [ElementaryOp.WellFormed])).map _ = _
  simp [runStep, QuantumStep.enabled, QuantumCircuit.runOp, Function.comp_def, PMF.map]
  have measured : ((Density.basis ((![false] : QWord 1), ())).applyUnitary
      (onFirst ((PaperGate.h 0).matrix (by simp [PaperGate.WellFormed])))).measure
      (fun x => x.1 (0 : Fin 1)) = _ := hadamard_zero_measurement (0 : Fin 1) ![false] rfl
  rw [measured, PMF.bind_map]
  simp [Function.comp_def, measure_basis]

end Measurement

section Code

example : (PaperGate.cnot 2 0).WellFormed 3 ∧ ¬ (PaperGate.cnot 0 0).WellFormed 3 ∧
    ¬ (PaperGate.t 3).WellFormed 3 := by simp [PaperGate.WellFormed]

example : (ElementaryOp.measure 1).WellFormed 2 ∧ ¬ (ElementaryOp.measure 2).WellFormed 2 ∧
    (ElementaryOp.measure 1).isMeasurement ∧ !(ElementaryOp.gate (.h 1)).isMeasurement := by
  simp [ElementaryOp.WellFormed, ElementaryOp.isMeasurement]

private def recorded : QuantumStep := (some (1, true), .measure 0)

example : recorded.enabled [none, some true] ∧ !(recorded.enabled [none, some false]) ∧
    !(recorded.enabled [some true, none]) ∧ !(recorded.enabled [some true]) := by
  decide

example : encPaperGate (.h 0) ≠ encPaperGate (.t 0) ∧
    encElementaryOp (.measure 0) ≠ encElementaryOp (.gate (.h 0)) ∧
    encQuantumStep recorded ≠ encQuantumStep (none, .measure 0) := by decide

example : circuit.enc = Cslib.Encoding.encList encQuantumStep circuit.steps := rfl

end Code

end LevelledHE.Sanity.P2.Quantum

end
