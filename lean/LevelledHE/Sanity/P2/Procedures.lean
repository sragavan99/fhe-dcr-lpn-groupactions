module

public import LevelledHE.Defs.P2.OperationGenerators
public import LevelledHE.Defs.P2.Procedures
public import LevelledHE.Sanity.P2.Primitives
public import LevelledHE.Sanity.P2.Transition
public import CslibFrontier.Computability.Circuit.Quantum.CircuitSizeLowerBound.StatePacking
public import CslibFrontier.Foundations.Quantum.Bell
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Sanity checks of implementations and procedures

The circuit measures a zero ancilla and a true input, designates the ancilla result, and
keeps the input and the reference. A Bell-state entry checks the joint quantum part of the
error law. The full-record checks include every performed measurement in execution order.
-/

@[expose] public section

namespace LevelledHE.Sanity.P2.Procedures

open LevelledHE.P2 Cslib Cslib.Encoding Cslib.Probability Cslib.Quantum Matrix
open LevelledHE.Sanity.P2.Family (two)
open LevelledHE.Sanity.P2.Primitives (bit fitThree outside three_excludes_unused_word two_fourier_hadamard)
open LevelledHE.Sanity.P2.Quantum (apply_basis apply_basis_entry basis_entry hadamard_place_entry
  measure_basis measure_of_branches reindex_basis tensor_basis)
open LevelledHE.Sanity.P2.Transition (three)
open scoped Kronecker

section Implementation

def measurementCircuit : QuantumCircuit 2 where
  steps := [(none, .measure 1), (none, .measure 0)]
  valid_op i := by fin_cases i <;> simp [ElementaryOp.WellFormed]
  valid_control i _ _ := by fin_cases i <;> simp

def keepsInput : CircuitImplementation 1 1 1 where
  ancillas := 1
  circuit := measurementCircuit
  kept := oneWire 0
  measured := ⟨fun _ => ⟨⟨0, by decide⟩, by decide⟩, fun _ _ _ => Subsingleton.elim _ _⟩

theorem implementation_selectors :
    keepsInput.encode = encProd Turing.MultiTapeTM.encUnary (encProd QuantumCircuit.enc (encProd (encList encNat)
      (encList encNat))) (1, measurementCircuit, [0], [0]) := rfl

private theorem basis_discard_second {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (x : ι) (y : κ) :
    (Density.basis (x, y)).discardSecond = Density.basis x := by
  rw [← tensor_basis]
  apply Subtype.ext
  simp [Density.discardSecond, Density.tensor, partialTraceRight_kronecker,
    (Density.basis y).property.trace_eq_one]

private theorem measurement_circuit_history {R : Type} [Fintype R] [DecidableEq R] (b : Bool) (r : R) :
    measurementCircuit.run (Density.basis (![b, false], r)) =
      PMF.pure ([some false, some b], Density.basis (![b, false], r)) := by
  let ρ := Density.basis ((![b, false] : QWord 2), r)
  let advance (law : PMF (List (Option Bool) × Density (QWord 2 × R)))
      (op : ElementaryOp) (valid : op.WellFormed 2) :=
    law.bind fun (history, state) =>
      (QuantumCircuit.runOp op valid state).map fun (outcome, post) => (history ++ [outcome], post)
  have hindices : List.finRange measurementCircuit.steps.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
  rw [QuantumCircuit.run, hindices]
  change advance (advance (PMF.pure ([], ρ)) (.measure 1) (by simp [ElementaryOp.WellFormed]))
    (.measure 0) (by simp [ElementaryOp.WellFormed]) = _
  simp [advance, ρ, QuantumCircuit.runOp, measure_basis, PMF.pure_map]

set_option backward.isDefEq.respectTransparency false in
/-- The implementation runs both measurements, exposes the requested one, and discards
the ancilla while keeping the input and the external reference. -/
theorem implementation_outcome (r : Bool) :
    keepsInput.run (Density.basis (bit true, r)) =
      PMF.pure (bit false, Density.basis (bit true, r)) := by
  classical
  rw [CircuitImplementation.run, CircuitImplementation.runWithRecord, PMF.map_comp]
  simp only [tensor_basis, reindex_basis]
  change (measurementCircuit.run
    (Density.basis (((Equiv.prodCongr (splitWord 1 1) (Equiv.refl Bool)).trans
      (swapLastRegisters _ _ _)).symm ((bit true, r), bit false)))).map _ = _
  have hinit : ((Equiv.prodCongr (splitWord 1 1) (Equiv.refl Bool)).trans
      (swapLastRegisters _ _ _)).symm ((bit true, r), bit false) =
      ((![true, false] : QWord 2), r) := by
    apply Prod.ext
    · funext j
      fin_cases j <;> rfl
    · rfl
  rw [hinit, measurement_circuit_history, PMF.pure_map]
  let split := (Equiv.prodCongr (splitEquiv keepsInput.keptWires) (Equiv.refl Bool)).trans
    (swapLastRegisters _ _ _)
  change PMF.pure (bit false, ((Density.basis ((![true, false] : QWord 2), r)).reindex
    split.symm).discardSecond) = _
  rw [reindex_basis, Equiv.symm_symm]
  let parts := splitEquiv keepsInput.keptWires (![true, false] : QWord 2)
  change PMF.pure (bit false, (Density.basis ((parts.1, r), parts.2)).discardSecond) = _
  have hw : parts.1 = bit true := by
    dsimp only [parts, splitEquiv_apply_fst]
    funext i
    fin_cases i
    rfl
  rw [basis_discard_second, hw]

theorem implementation_grid_and_input :
    PrimitiveCode.gridAngle 2 (1 : Fin (2 ^ 2)) = 1 / 4 ∧
    (bit true) ∈ (PrimitiveCode.rotated 2 (1 : Fin (2 ^ 2)) :
      PrimitiveCode 2 2 1 0 1).inputBasis two rfl := by
  simp [PrimitiveCode.gridAngle, PrimitiveCode.inputBasis]

def boolRegister : QWord 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool

noncomputable def jointBell : Density (QWord 1 × Bool) :=
  Density.reindex (⟨pureState bell, isDensityMatrix_pureState norm_bell⟩ : Density (Bool × Bool))
    (Equiv.prodCongr boolRegister (Equiv.refl Bool))

theorem bell_coherence :
    jointBell.val (bit false, false) (bit true, true) = 1 / 2 := by
  simp only [jointBell, Density.reindex, submatrix_apply, Equiv.prodCongr_apply,
    pureState_apply]
  change bell.ofLp (false, false) * star (bell.ofLp (true, true)) = _
  rw [bell_apply, bell_apply]
  simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, hsqrt]
  norm_num

private def quarterPhase (outcome reference : Bool) : ℂ :=
  if reference then (if outcome then Complex.I else -Complex.I) else 1

private noncomputable def invSqrtTwo : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private theorem inv_sqrt_two_mul_self : invSqrtTwo * invSqrtTwo = (1 / 2 : ℂ) := by
  rw [invSqrtTwo, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),
    Complex.ofReal_ofNat, one_div]

private noncomputable def quarterReference (outcome : Bool) : Density Bool :=
  (Primitives.equatorialDensity (-(1 / 4)) outcome).reindex boolRegister.symm

private noncomputable def bellWithWord : EuclideanSpace ℂ (QWord 1 × Bool) :=
  WithLp.toLp 2 fun x => bell.ofLp (boolRegister x.1, x.2)

private theorem joint_bell_pure : jointBell.val = pureState bellWithWord := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [jointBell, Density.reindex, submatrix_apply, Equiv.prodCongr_apply, pureState_apply,
    bellWithWord]

private theorem turn_phase_neg_quarter : turnPhase (-(1 / 4 : ℝ)) = -Complex.I := by
  rw [turnPhase, show 2 * Real.pi * -(1 / 4 : ℝ) = -(Real.pi / 2) by ring,
    Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private theorem quarter_gate_entry (q : QWord 1) (reference : Bool) :
    (rotatedGate (1 / 4)).val q (bit reference) =
      invSqrtTwo * quarterPhase (q 0) reference := by
  change (Gate.hadamard.val * diagonal (fun x : QWord 1 =>
    if x 0 then turnPhase (-(1 / 4 : ℝ)) else 1)) q (bit reference) = _
  rw [mul_diagonal, Gate.hadamard_apply, turn_phase_neg_quarter]
  cases reference <;> cases q 0 <;> simp [bit, invSqrtTwo, quarterPhase, mul_comm]

private theorem quarter_equatorial_amplitude (b r : Bool) :
    (equatorial (-(1 / 4)) b).ofLp (bit r) = invSqrtTwo * quarterPhase b r := by
  rw [equatorial, unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (bit b)]
  · rw [ket_apply, ite_eq_left rfl, mul_one]
    change (diagonal (fun x : QWord 1 => if x 0 then turnPhase (-(1 / 4 : ℝ)) else 1) *
      Gate.hadamard.val) (bit r) (bit b) = _
    rw [diagonal_mul, Gate.hadamard_apply, turn_phase_neg_quarter]
    cases b <;> cases r <;> simp [bit, invSqrtTwo, quarterPhase, mul_comm]
  · intro u _ hu
    simp [ket_apply, hu]
  · simp

private theorem quarter_reference_entry (b r r' : Bool) :
    (quarterReference b).val r r' =
      (invSqrtTwo * quarterPhase b r) * star (invSqrtTwo * quarterPhase b r') := by
  simp only [quarterReference, Density.reindex, submatrix_apply, Primitives.equatorialDensity,
    pureState_apply]
  change (equatorial (-(1 / 4)) b).ofLp (bit r) *
      star ((equatorial (-(1 / 4)) b).ofLp (bit r')) = _
  rw [quarter_equatorial_amplitude, quarter_equatorial_amplitude]

private theorem rotated_bell_amplitude (q : QWord 1) (reference : Bool) :
    (unitaryEquiv (onFirst (rotatedGate (1 / 4))) bellWithWord).ofLp (q, reference) =
      quarterPhase (q 0) reference / 2 := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have sumRef (u : QWord 1) :
      (∑ r : Bool, (onFirst (rotatedGate (1 / 4))).val (q, reference) (u, r) *
        bellWithWord.ofLp (u, r)) =
        (rotatedGate (1 / 4)).val q u * bellWithWord.ofLp (u, reference) := by
    rw [Finset.sum_eq_single reference]
    · simp [onFirst_apply]
    · intro r _ hr
      simp [onFirst_apply, Ne.symm hr]
    · simp
  simp_rw [sumRef]
  rw [Finset.sum_eq_single (bit reference)]
  · change (rotatedGate (1 / 4)).val q (bit reference) * bell.ofLp (reference, reference) = _
    rw [bell_apply, ite_eq_left rfl, quarter_gate_entry, Complex.ofReal_inv]
    calc
      invSqrtTwo * quarterPhase (q 0) reference * invSqrtTwo =
          quarterPhase (q 0) reference * (invSqrtTwo * invSqrtTwo) := by ring
      _ = _ := by rw [inv_sqrt_two_mul_self, mul_one_div]
  · intro u _ hu
    change _ * bell.ofLp (boolRegister u, reference) = 0
    have h : boolRegister u ≠ reference := fun he => hu (boolRegister.injective he)
    rw [bell_apply, ite_eq_right h, mul_zero]
  · simp

private theorem quarter_bell_measured :
    ((jointBell.applyUnitary (onFirst (rotatedGate (1 / 4)))).measure (fun w => w.1 0)) =
      (PMF.uniformOfFintype Bool).map fun b => (b, (Density.basis (bit b)).tensor (quarterReference b)) := by
  have hval : (jointBell.applyUnitary (onFirst (rotatedGate (1 / 4)))).val =
      pureState (unitaryEquiv (onFirst (rotatedGate (1 / 4))) bellWithWord) := by
    let U := onFirst (κ := Bool) (rotatedGate (1 / 4))
    change U.val * jointBell.val * star U.val = _
    rw [joint_bell_pure, star_eq_conjTranspose, mul_pureState_mul_conjTranspose]
    rfl
  apply measure_of_branches
  intro b
  ext ⟨q, r⟩ ⟨q', r'⟩
  have word_eq_bit (x : QWord 1) : x = bit b ↔ x 0 = b :=
    ⟨fun h => congrFun h 0, fun h => boolRegister.injective h⟩
  simp only [classicalDensityBranch_apply, hval, pureState_apply, rotated_bell_amplitude,
    Matrix.smul_apply, PMF.uniformOfFintype_bool_apply_toReal, Density.tensor, kronecker_apply,
    basis_entry, word_eq_bit, quarter_reference_entry]
  by_cases h : q 0 = b ∧ q' 0 = b
  · obtain ⟨hq, hq'⟩ := h
    simp only [hq, hq', and_self, ↓reduceIte, one_mul, Complex.real_smul]
    have hconj : star invSqrtTwo = invSqrtTwo := by
      simp [invSqrtTwo]
    rw [star_mul, hconj, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    calc
      quarterPhase b r / 2 * star (quarterPhase b r' / 2) =
          (1 / 2 : ℂ) * ((1 / 2) * (quarterPhase b r * star (quarterPhase b r'))) := by
        simp only [star_div₀, star_ofNat]
        ring
      _ = _ := by rw [← inv_sqrt_two_mul_self]; ring
  · simp [h]

/-- The exact joint law at one-quarter turn has fair outcomes and the two opposite-phase
conditional reference states. -/
theorem rotated_bell_quarter_turn :
    rotatedMeasurement (1 / 4) jointBell =
      (PMF.uniformOfFintype Bool).map fun b =>
        (b, (Primitives.equatorialDensity (-(1 / 4)) b).reindex boolRegister.symm) := by
  change rotatedMeasurement (1 / 4) jointBell = (PMF.uniformOfFintype Bool).map fun b =>
    (b, quarterReference b)
  delta rotatedMeasurement
  rw [quarter_bell_measured, PMF.map_comp]
  congr 1
  funext b
  have href : ((Density.basis (bit b)).tensor (quarterReference b)).discardFirst =
      quarterReference b := by
    apply Subtype.ext
    simp [Density.discardFirst, Density.tensor, partialTraceLeft_kronecker,
      (Density.basis (bit b)).property.trace_eq_one]
  simp [href]

private theorem recorded_pure {A ι : Type*} [Fintype ι] [DecidableEq A]
    (a : A) (ρ : Density ι) (x y : ι) :
    PrimitiveCode.recordedState (PMF.pure (a, ρ)) (a, x) (a, y) = ρ.val x y := by
  classical
  simp only [PrimitiveCode.recordedState, Matrix.of_apply, ↓reduceIte]
  rw [tsum_eq_single ρ]
  · simp
  · intro σ hσ
    simp [PMF.pure_apply, hσ, Ne.symm]

/-- The visible outcome register is block diagonal and the joint Bell coherence survives in
its occupied block. -/
theorem recorded_reference :
    PrimitiveCode.recordedState (PMF.pure (true, jointBell))
      (true, bit false, false) (true, bit true, true) = 1 / 2 ∧
    PrimitiveCode.recordedState (PMF.pure (true, jointBell))
      (false, bit false, false) (true, bit true, true) = 0 := by
  exact ⟨(recorded_pure true jointBell _ _).trans bell_coherence, by
    simp [PrimitiveCode.recordedState]⟩

noncomputable def independentBellMarginals : Density (QWord 1 × Bool) :=
  jointBell.discardSecond.tensor jointBell.discardFirst

private theorem bell_marginal_off_diagonal :
    jointBell.discardSecond.val (bit false) (bit true) = 0 := by
  simp only [Density.discardSecond, partialTraceRight_apply, jointBell, Density.reindex,
    submatrix_apply, Equiv.prodCongr_apply, pureState_apply]
  change ∑ r : Bool, bell.ofLp (false, r) * star (bell.ofLp (true, r)) = _
  rw [Fintype.sum_bool]
  simp [bell_apply]

private theorem product_marginals_off_diagonal :
    PrimitiveCode.recordedState (PMF.pure (true, independentBellMarginals))
      (true, bit false, false) (true, bit true, true) = 0 := by
  rw [recorded_pure]
  simp [independentBellMarginals, Density.tensor, bell_marginal_off_diagonal]

/-- The two joint states have identical retained and reference marginals and the same
classical outcome. Erasing their correlations changes the score for this Bell input. -/
theorem erasing_bell_correlations_changes_score :
    independentBellMarginals.discardSecond = jointBell.discardSecond ∧
    independentBellMarginals.discardFirst = jointBell.discardFirst ∧
    0 < traceDistance
      (PrimitiveCode.recordedState (PMF.pure (true, jointBell)))
      (PrimitiveCode.recordedState (PMF.pure (true, independentBellMarginals))) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    simp [independentBellMarginals, Density.discardSecond, Density.tensor,
      partialTraceRight_kronecker, jointBell.discardFirst.property.trace_eq_one]
  · apply Subtype.ext
    simp [independentBellMarginals, Density.discardFirst, Density.tensor,
      partialTraceLeft_kronecker, jointBell.discardSecond.property.trace_eq_one]
  · refine lt_of_le_of_ne (traceDistance_nonneg _ _) ?_
    intro zero
    have equal := (traceDistance_eq_zero_iff _ _).mp zero.symm
    have entry := congrArg (fun m : Matrix (Bool × (QWord 1 × Bool)) _ ℂ =>
      m (true, bit false, false) (true, bit true, true)) equal
    rw [recorded_reference.1, product_marginals_off_diagonal] at entry
    norm_num at entry

def rotatedCode : PrimitiveCode 2 2 1 0 1 := .rotated 2 1

/-- The implementation specification applies to the entangled input with the Boolean
reference. A specification ranging only over a one-point reference cannot imply this directly. -/
theorem error_on_entangled_input (I : CircuitImplementation 1 0 1) (ε : ℝ)
    (h : rotatedCode.HasError two rfl I ε) :
    traceDistance (PrimitiveCode.recordedState (I.run jointBell))
      (PrimitiveCode.recordedState (rotatedCode.exact two rfl jointBell)) ≤ ε := by
  apply h Bool jointBell
  intro x y hy
  simp [rotatedCode, PrimitiveCode.inputBasis] at hy

end Implementation

section Program

def branch : Program 2 2 1 Bool := do
  let bit ← Program.measureBit 0
  if bit then
    Program.applyGate (.h 0) (by simp [PaperGate.WellFormed])
    pure false
  else
    pure true

def branchProcedure : Procedure 2 2 Bool := ⟨1, branch⟩

theorem branch_query :
    branch.maxOperations false = 2 ∧ branch.maxOperations true = 0 ∧
    branch.command (fun b => [b]) 1 [false] = some [false, false, false, true] ∧
    branch.command (fun b => [b]) 1 [true] = some ([false, false, true] ++ encPaperGate (.h 0)) ∧
    (branch.command (fun b => [b]) 1 []).isNone := by decide

theorem exact_branch_output : branchProcedure.runExact two = PMF.pure ([false], true) := by
  unfold Procedure.runExact Procedure.initialState Program.runExact
  change (((Density.basis (bit false)).measure (fun w => w 0)).bind
    (fun (b, ρ) => Program.runWith (fun _ _ => PrimitiveCode.placeExact two)
      (if b then .gate (.h 0) (by simp [PaperGate.WellFormed]) (.done false) else .done true)
      ρ 1 [b])).map (fun (h, a, _) => (h, a)) = _
  rw [measure_basis, PMF.pure_bind]
  simp [Program.runWith, bit, PMF.pure_map]

/-- A primitive after an ordinary measurement. The schedule sees that measurement and the
operation index before producing its own outcome. -/
def scheduleProbe : Program 2 2 1 Bool := do
  let _ ← Program.measureBit 0
  Program.measureRotated 2 (1 : Fin (2 ^ 2)) 0

noncomputable def indexedRun : RunPrimitive 2 2 1 :=
  fun step history {_ _ _} _ _ ρ =>
    PMF.pure (fun _ => (step == 1) && (history == [true]), ρ)

theorem schedule_uses_history :
    scheduleProbe.runWith indexedRun (Density.basis (bit true)) 0 [] =
      PMF.pure ([true, true], true, Density.basis (bit true)) ∧
    scheduleProbe.runWith indexedRun (Density.basis (bit false)) 0 [] =
      PMF.pure ([false, false], false, Density.basis (bit false)) := by
  have h (b : Bool) : scheduleProbe.runWith indexedRun (Density.basis (bit b)) 0 [] =
      PMF.pure ([b, b], b, Density.basis (bit b)) := by
    change (Program.measure 0 (fun _ => Program.primitive (.rotated 2 (1 : Fin (2 ^ 2)))
      (oneWire 0) (fun bits => .done (bits 0)))).runWith indexedRun (Density.basis (bit b)) 0 [] = _
    cases b <;> simp [Program.runWith, indexedRun, measure_basis, bit]
  exact ⟨h true, h false⟩

def keepingAll {n : ℕ} (circuit : QuantumCircuit n) : CircuitImplementation n n 0 where
  ancillas := 0
  circuit := circuit
  kept := Function.Embedding.refl (Fin n)
  measured := ⟨Fin.elim0, by intro i; exact i.elim0⟩

def identityImplementation (n : ℕ) : CircuitImplementation n n 0 :=
  keepingAll ⟨[], fun i => i.elim0, fun i => i.elim0⟩

private theorem keeping_all_input {n : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (ρ : Density (QWord n × R)) :
    ((ρ.tensor (Density.basis (fun _ : Fin 0 => false))).reindex
      ((Equiv.prodCongr (splitWord n 0) (Equiv.refl R)).trans (swapLastRegisters _ _ _))) = ρ := by
  let zero : QWord 0 := fun _ => false
  let layout := (Equiv.prodCongr (splitWord n 0) (Equiv.refl R)).trans (swapLastRegisters _ _ _)
  have split (x : QWord n × R) : layout x = (x, zero) := by
    refine Prod.ext (Prod.ext ?_ rfl) (Subsingleton.elim _ _)
    funext i
    rfl
  apply Subtype.ext
  ext i j
  change (ρ.val ⊗ₖ (Density.basis zero).val) (layout i) (layout j) = ρ.val i j
  rw [split i, split j, kronecker_apply, basis_entry]
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem keeping_all_output {n : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (circuit : QuantumCircuit n) (ρ : Density (QWord n × R)) :
    let layout := (Equiv.prodCongr (splitEquiv (keepingAll circuit).keptWires) (Equiv.refl R)).trans
      (swapLastRegisters _ _ _)
    (ρ.reindex layout.symm).discardSecond = ρ := by
  classical
  let I := keepingAll circuit
  let zero : OutsideWires I.keptWires := fun _ => false
  let layout := (Equiv.prodCongr (splitEquiv I.keptWires) (Equiv.refl R)).trans (swapLastRegisters _ _ _)
  have all_wires (w : Fin n) : I.keptWires w = w := Fin.ext rfl
  have empty (j : {j // ¬ ∃ i, I.keptWires i = j}) : False := j.2 ⟨j.val, all_wires j.val⟩
  have split (x : QWord n × R) : layout x = (x, zero) := by
    apply Prod.ext
    · apply Prod.ext
      · funext w
        exact congrArg x.1 (all_wires w)
      · rfl
    · funext w
      exact (empty w).elim
  apply Subtype.ext
  ext i j
  change partialTraceRight (ρ.val.submatrix layout.symm layout.symm) i j = ρ.val i j
  rw [partialTraceRight_apply]
  simp only [submatrix_apply]
  rw [Finset.sum_eq_single zero]
  · rw [← split i, ← split j, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · intro w _ hw
    exact (hw (funext fun k => (empty k).elim)).elim
  · simp

set_option backward.isDefEq.respectTransparency false in
private theorem keeping_all_run {n : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (circuit : QuantumCircuit n) (ρ : Density (QWord n × R)) :
    (keepingAll circuit).run ρ = (circuit.run ρ).map fun (_, post) => (Fin.elim0, post) := by
  classical
  rw [CircuitImplementation.run, CircuitImplementation.runWithRecord, PMF.map_comp]
  have init := keeping_all_input ρ
  change ((circuit.run ((ρ.tensor (Density.basis (fun _ : Fin 0 => false))).reindex
    ((Equiv.prodCongr (splitWord n 0) (Equiv.refl R)).trans (swapLastRegisters _ _ _)))).map _) = _
  rw [init]
  congr 1
  funext result
  rcases result with ⟨history, state⟩
  change ((fun i => ((keepingAll circuit).measured i).read history), _) = (Fin.elim0, state)
  exact Prod.ext (Subsingleton.elim _ _) (keeping_all_output circuit state)

def singleHadamard : QuantumCircuit 2 where
  steps := [(none, .gate (.h 0))]
  valid_op i := by fin_cases i; simp [ElementaryOp.WellFormed, PaperGate.WellFormed]
  valid_control i _ _ := by fin_cases i; simp

def hadamardImplementation := keepingAll singleHadamard

private theorem hadamard_implementation_run {R : Type} [Fintype R] [DecidableEq R]
    (ρ : Density (QWord 2 × R)) : hadamardImplementation.run ρ =
      PMF.pure (Fin.elim0, ρ.applyUnitary (onFirst ((PaperGate.h 0).matrix (by simp [PaperGate.WellFormed])))) := by
  have indices : List.finRange singleHadamard.steps.length = [⟨0, by decide⟩] := rfl
  rw [hadamardImplementation, keeping_all_run, QuantumCircuit.run, indices]
  change ((PMF.pure (([] : List (Option Bool)), ρ)).bind fun (history, state) =>
    (QuantumCircuit.runOp (n := 2) (.gate (.h 0))
      (by simp [ElementaryOp.WellFormed, PaperGate.WellFormed]) state).map
      fun (outcome, post) => (history ++ [outcome], post)).map _ = _
  simp [QuantumCircuit.runOp, PMF.pure_map]

def fourierCode : PrimitiveCode 2 2 2 2 0 := .fourier

/-- One low-wire H implements the order-two Fourier transform exactly on supported inputs
with any finite reference. -/
theorem hadamard_has_zero_error : fourierCode.HasError two rfl hadamardImplementation 0 := by
  intro R _ _ ρ supported
  change ρ.SupportedOn {x | x.1 ∈ groupBasis two.orderUpper.le} at supported
  rw [hadamard_implementation_run]
  change traceDistance (PrimitiveCode.recordedState (PMF.pure ((Fin.elim0 : QWord 0),
    ρ.applyUnitary (onFirst ((PaperGate.h 0).matrix (by simp [PaperGate.WellFormed]))))))
    (PrimitiveCode.recordedState (PMF.pure ((Fin.elim0 : QWord 0),
      ρ.applyUnitary (onFirst (fourierGate two.orderUpper.le)))))
    ≤ 0
  rw [two_fourier_hadamard ρ supported, traceDistance_self]

private theorem basis_supported {I : Type*} [Fintype I] [DecidableEq I] {allowed : Set I}
    (x : I) (inside : x ∈ allowed) : (Density.basis x).SupportedOn allowed := by
  intro i j bad
  rw [basis_entry, ite_eq_right]
  rintro ⟨rfl, rfl⟩
  exact bad.elim (· inside) (· inside)

/-- The identity circuit fails the zero-error specification on the group basis vector for zero. -/
theorem identity_has_nonzero_fourier_error :
    ¬ fourierCode.HasError two rfl (identityImplementation 2) 0 := by
  intro valid
  let x : QWord 2 × Unit := (groupEncoding two.orderUpper.le 0, ())
  let ρ := Density.basis x
  let U := onFirst (κ := Unit) ((PaperGate.h 0).matrix (n := 2) (by simp [PaperGate.WellFormed]))
  have support : ρ.SupportedOn {w | w.1 ∈ groupBasis two.orderUpper.le} := basis_supported x ⟨0, rfl⟩
  have h := valid Unit ρ support
  have id_run : (identityImplementation 2).run ρ = PMF.pure (Fin.elim0, ρ) := by
    rw [identityImplementation, keeping_all_run, QuantumCircuit.run]
    simp [PMF.pure_map]
  rw [id_run] at h
  change traceDistance (PrimitiveCode.recordedState (PMF.pure ((Fin.elim0 : QWord 0), ρ)))
    (PrimitiveCode.recordedState (PMF.pure ((Fin.elim0 : QWord 0),
      ρ.applyUnitary (onFirst (fourierGate two.orderUpper.le))))) ≤ 0 at h
  rw [two_fourier_hadamard ρ support] at h
  have equal := (traceDistance_eq_zero_iff _ _).mp (le_antisymm h (traceDistance_nonneg _ _))
  have entry := congrArg (fun m : Matrix (QWord 0 × (QWord 2 × Unit)) _ ℂ =>
    m (Fin.elim0, x) (Fin.elim0, x)) equal
  rw [recorded_pure, recorded_pure] at entry
  change ρ.val x x = (ρ.applyUnitary U).val x x at entry
  have hentry : U.val x x = (↑((Real.sqrt 2)⁻¹) : ℂ) := by
    have low : x.1 0 = false := rfl
    change (onFirst (κ := Unit) ((PaperGate.h 0).matrix (n := 2) (by simp [PaperGate.WellFormed]))).val
      x x = _
    rw [onFirst_apply, show ((PaperGate.h 0).matrix (n := 2) (by simp [PaperGate.WellFormed])).val
      x.1 x.1 = _ from hadamard_place_entry (0 : Fin 2) x.1 x.1]
    simp [low]
  have half : (↑((Real.sqrt 2)⁻¹) : ℂ) * star (↑((Real.sqrt 2)⁻¹) : ℂ) = 1 / 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [show ρ.val x x = 1 by simp [ρ, basis_entry], show (ρ.applyUnitary U).val x x = _ from
    apply_basis_entry U x x x, hentry, half] at entry
  norm_num at entry

/-- The zero basis state already distinguishes identity from order-two Fourier above 7/10. -/
theorem identity_has_no_seven_tenths_fourier_error :
    ¬ fourierCode.HasError two rfl (identityImplementation 2) (7 / 10) := by
  classical
  intro valid
  let x : QWord 2 × Unit := (groupEncoding two.orderUpper.le 0, ())
  let ρ := Density.basis x
  let U := onFirst (κ := Unit) ((PaperGate.h 0).matrix (n := 2) (by simp [PaperGate.WellFormed]))
  have support : ρ.SupportedOn {w | w.1 ∈ groupBasis two.orderUpper.le} := basis_supported x ⟨0, rfl⟩
  have identity : (identityImplementation 2).run ρ = PMF.pure (Fin.elim0, ρ) := by
    rw [identityImplementation, keeping_all_run, QuantumCircuit.run]
    simp [PMF.pure_map]
  have h := valid Unit ρ support
  rw [identity] at h
  change traceDistance (PrimitiveCode.recordedState (PMF.pure ((Fin.elim0 : QWord 0), ρ)))
    (PrimitiveCode.recordedState (PMF.pure ((Fin.elim0 : QWord 0),
      ρ.applyUnitary (onFirst (fourierGate two.orderUpper.le))))) ≤ 7 / 10 at h
  rw [two_fourier_hadamard ρ support] at h
  let Index := QWord 0 × (QWord 2 × Unit)
  let zero : Index := (Fin.elim0, x)
  let image : EuclideanSpace ℂ Index := WithLp.toLp 2 (fun i : Index => U.val i.2 x)
  have recorded (σ : Density (QWord 2 × Unit)) :
      PrimitiveCode.recordedState (PMF.pure ((Fin.elim0 : QWord 0), σ)) =
        Matrix.of (fun i j : Index => σ.val i.2 j.2) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    obtain rfl : i = (Fin.elim0 : QWord 0) := Subsingleton.elim _ _
    obtain rfl : j = (Fin.elim0 : QWord 0) := Subsingleton.elim _ _
    exact recorded_pure _ σ a b
  have start : Matrix.of (fun i j : Index => ρ.val i.2 j.2) = pureState (ket zero) := by
    have coord (i : Index) : i = zero ↔ i.2 = x :=
      ⟨congrArg Prod.snd, fun h => Prod.ext (Subsingleton.elim _ _) h⟩
    ext i j
    change (Density.basis x).val i.2 j.2 = pureState (ket zero) i j
    simp only [basis_entry, pureState_apply, ket_apply, coord]
    split_ifs <;> simp_all
  have finish : Matrix.of (fun i j : Index => (ρ.applyUnitary U).val i.2 j.2) = pureState image := by
    ext i j
    rw [Matrix.of_apply, pureState_apply]
    exact apply_basis_entry U x i.2 j.2
  have norm_image : ‖image‖ = 1 := by
    have tr : (pureState image).trace = 1 := by
      rw [← finish]
      let : Unique (QWord 0) := ⟨⟨Fin.elim0⟩, fun _ => Subsingleton.elim _ _⟩
      simpa [Matrix.trace, Index, Fintype.sum_prod_type] using (ρ.applyUnitary U).property.trace_eq_one
    have sq : ‖image‖ ^ 2 = 1 := by
      exact_mod_cast ((trace_pureState image).symm.trans tr)
    nlinarith [norm_nonneg image]
  have overlap : inner ℂ (ket zero) image = (↑((Real.sqrt 2)⁻¹) : ℂ) := by
    rw [ket, EuclideanSpace.inner_single_left, map_one, one_mul]
    change U.val x x = _
    have low : x.1 0 = false := rfl
    rw [onFirst_apply, show ((PaperGate.h 0).matrix (n := 2) (by simp [PaperGate.WellFormed])).val
      x.1 x.1 = _ from hadamard_place_entry (0 : Fin 2) x.1 x.1]
    simp [low]
  have overlap_sq : ‖inner ℂ (ket zero) image‖ ^ 2 = 1 / 2 := by
    rw [overlap, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [recorded, recorded, start, finish, traceDistance_pureState (norm_ket zero) norm_image,
    overlap_sq] at h
  have small := mul_le_mul h h (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 7 / 10)
  rw [Real.mul_self_sqrt (by norm_num)] at small
  norm_num at small

/-- On the order-three action, actor one at point zero XORs the low bit of the target.
Reversing the actor's sign would XOR its high bit. -/
theorem order_three_action_orientation :
    coherentActionBasis three.orderUpper.le three.pointEncoding three.act
      (groupEncoding three.orderUpper.le 1, three.pointEncoding 0, ![true, true]) =
      (groupEncoding three.orderUpper.le 1, three.pointEncoding 0, ![false, true]) := by
  let actor := groupEncoding three.orderUpper.le 1
  let point := three.pointEncoding 0
  change (actor, point, fun i => (![true, true] : QWord 2) i ^^
    actionMask three.orderUpper.le three.pointEncoding three.act actor point i) = _
  have ha : ∃ a, groupEncoding three.orderUpper.le a = actor := ⟨1, rfl⟩
  have hx : ∃ x, three.pointEncoding x = point := ⟨0, rfl⟩
  unfold actionMask
  rw [dite_eq_left ha, dite_eq_left hx,
    (groupEncoding three.orderUpper.le).injective (Classical.choose_spec ha),
    three.pointEncoding.injective (Classical.choose_spec hx)]
  decide

def swappedActionWires : Fin 6 ↪ Fin 7 :=
  ⟨![1, 0, 2, 3, 4, 5], by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

set_option backward.isDefEq.respectTransparency false in
/-- Place the order-three action with the group's low wire at physical position one and its
high wire at position zero. The target changes and the seventh wire stays true. -/
theorem place_exact_non_monotone :
    (PrimitiveCode.action : PrimitiveCode 2 2 6 6 0).placeExact three swappedActionWires
      (Density.basis (![false, true, false, false, true, true, true] : QWord 7)) =
    PMF.pure (Fin.elim0, Density.basis ![false, true, false, false, false, true, true]) := by
  classical
  let e := splitEquiv swappedActionWires
  let x : QWord 7 := ![false, true, false, false, true, true, true]
  let y : QWord 7 := ![false, true, false, false, false, true, true]
  let u : QWord 6 := ![true, false, false, false, true, true]
  let v : QWord 6 := ![true, false, false, false, false, true]
  let E := coherentBasisEquiv 2 2
  have hx : (e x).1 = u := by
    rw [splitEquiv_apply_fst]
    decide +kernel
  have hy : (e y).1 = v := by
    rw [splitEquiv_apply_fst]
    decide +kernel
  have href : (e x).2 = (e y).2 := by
    have wires : ∀ j : Fin 7, j ≠ 6 → ∃ i, swappedActionWires i = j := by decide +kernel
    funext j
    have last : j.val = (6 : Fin 7) := by by_contra h; exact j.property (wires j.val h)
    simp [e, x, y, last]
  have hperm : v = E.symm (coherentActionBasis three.orderUpper.le three.pointEncoding three.act (E u)) := by
    apply E.injective
    rw [Equiv.apply_symm_apply]
    have hu : E u = (groupEncoding three.orderUpper.le 1, three.pointEncoding 0, ![true, true]) := by
      decide +kernel
    rw [hu, order_three_action_orientation]
    decide +kernel
  let U := coherentActionGate three.orderUpper.le three.pointEncoding three.act
  have changed : (Density.basis (e x)).applyUnitary (onFirst U) = Density.basis (e y) := by
    rw [show e x = (u, (e x).2) from Prod.ext hx rfl, show e y = (v, (e y).2) from Prod.ext hy rfl]
    apply apply_basis
    rintro ⟨z, r⟩
    rw [onFirst_apply]
    have h : U.val z u = if z = E.symm
        (coherentActionBasis three.orderUpper.le three.pointEncoding three.act (E u)) then 1 else 0 :=
      Gate.ofPerm_apply _ z u
    rw [h, ← hperm, href]
    by_cases hz : z = v <;> by_cases hr : r = (e y).2 <;> simp [Prod.ext_iff, hz, hr]
  unfold PrimitiveCode.placeExact PrimitiveCode.placeRun
  simp only [reindex_basis, Equiv.symm_symm]
  change (PMF.pure (Fin.elim0, (Density.basis (e x)).applyUnitary (onFirst U))).map _ = _
  rw [changed, PMF.pure_map]
  change PMF.pure (Fin.elim0, (Density.basis (e y)).reindex e) = PMF.pure (Fin.elim0, Density.basis y)
  rw [reindex_basis, Equiv.symm_apply_apply]

def selectedRead (fromInput : Bool) : CircuitImplementation 1 0 1 where
  ancillas := 1
  circuit := measurementCircuit
  kept := ⟨Fin.elim0, by intro i; exact i.elim0⟩
  measured := ⟨fun _ =>
    if fromInput then ⟨⟨1, by decide⟩, by decide⟩ else ⟨⟨0, by decide⟩, by decide⟩,
    fun _ _ _ => Subsingleton.elim _ _⟩

def selectedSchedule : CircuitSchedule 2 2 := fun step history {_ _ _} code =>
  match code with
  | .fourier => identityImplementation 2
  | .action => identityImplementation 6
  | .rotated _ _ => selectedRead (step == 1 && history == [true])

/-- At a single call index and rotation code, the schedule selects different measured outputs
after the two histories. No fixed schedule induces it (L41). -/
theorem selected_schedule_not_fixed (schedule : FixedSchedule 2 2) :
    schedule.toImplementationSchedule ≠ .implemented selectedSchedule := by
  intro agrees
  let measurementIndex (impl : ImplementationSchedule 2 2) (history : List Bool) : ℕ :=
    match impl with
    | .exact => 0
    | .implemented select => ((select 1 history rotatedCode).measured 0).val.val
  have same : measurementIndex schedule.toImplementationSchedule [false] =
      measurementIndex schedule.toImplementationSchedule [true] := by
    cases schedule <;> rfl
  rw [agrees] at same
  exact Nat.zero_ne_one same

set_option backward.isDefEq.respectTransparency false in
private theorem selected_read_law {R : Type} [Fintype R] [DecidableEq R]
    (fromInput b : Bool) (r : R) :
    (selectedRead fromInput).runWithRecord (Density.basis (bit b, r)) =
      PMF.pure (([false, b], bit (fromInput && b)), Density.basis ((Fin.elim0 : QWord 0), r)) := by
  classical
  rw [CircuitImplementation.runWithRecord]
  simp only [tensor_basis, reindex_basis]
  change (measurementCircuit.run
    (Density.basis (((Equiv.prodCongr (splitWord 1 1) (Equiv.refl R)).trans
      (swapLastRegisters _ _ _)).symm ((bit b, r), bit false)))).map _ = _
  have hinit : ((Equiv.prodCongr (splitWord 1 1) (Equiv.refl R)).trans
      (swapLastRegisters _ _ _)).symm ((bit b, r), bit false) =
      ((![b, false] : QWord 2), r) := by
    apply Prod.ext
    · funext j
      fin_cases j <;> rfl
    · rfl
  rw [hinit, measurement_circuit_history, PMF.pure_map]
  simp only [reindex_basis, Equiv.symm_symm]
  let parts := splitEquiv (selectedRead fromInput).keptWires (![b, false] : QWord 2)
  change PMF.pure (([false, b], fun j => ((selectedRead fromInput).measured j).read [some false, some b]),
    (Density.basis ((parts.1, r), parts.2)).discardSecond) = _
  rw [basis_discard_second, show parts.1 = (Fin.elim0 : QWord 0) from Subsingleton.elim _ _]
  cases fromInput <;> rfl

private theorem uniform_bit_mass (b : Bool) : (PMF.uniformOfFintype Bool b).toReal = 1 / 2 := by
  simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, one_div]

private theorem rotated_measurement_zero {R : Type} [Fintype R] [DecidableEq R]
    (φ : ℝ) (reference : R) :
    rotatedMeasurement φ (Density.basis (bit false, reference)) =
      (PMF.uniformOfFintype Bool).map fun b => (b, Density.basis reference) := by
  classical
  let U := onFirst (κ := R) (rotatedGate φ)
  let basis (b : Bool) := (bit b, reference)
  have column (y : QWord 1 × R) :
      U.val y (basis false) = if y.2 = reference then (↑((Real.sqrt 2)⁻¹) : ℂ) else 0 := by
    have localEntry : (rotatedGate φ).val y.1 (bit false) = (↑((Real.sqrt 2)⁻¹) : ℂ) := by
      change (Gate.hadamard.val * diagonal
        (fun x : QWord 1 => if x 0 then turnPhase (-φ) else 1)) y.1 (bit false) = _
      rw [mul_diagonal, Gate.hadamard_apply]
      simp [bit]
    change (onFirst (rotatedGate φ)).val y (bit false, reference) = _
    rw [onFirst_apply, localEntry]
    split <;> simp
  have half : (↑(Real.sqrt 2) : ℂ)⁻¹ * (↑(Real.sqrt 2) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
  have measured : ((Density.basis (basis false)).applyUnitary U).measure (fun y => y.1 0) =
      (PMF.uniformOfFintype Bool).map fun b => (b, Density.basis (basis b)) := by
    apply measure_of_branches
    intro b
    ext i j
    have isBasis (y : QWord 1 × R) : y = basis b ↔ y.1 0 = b ∧ y.2 = reference := by
      rw [Prod.ext_iff]
      exact and_congr ⟨fun h => congrFun h 0,
        fun h => funext fun k => (congrArg y.1 (Fin.eq_zero k)).trans h⟩ Iff.rfl
    simp only [classicalDensityBranch_apply, Matrix.smul_apply, apply_basis_entry, column,
      basis_entry, isBasis, uniform_bit_mass]
    by_cases hi : i.1 0 = b <;> by_cases hj : j.1 0 = b <;> simp [hi, hj]
    by_cases hiRef : i.2 = reference <;> by_cases hjRef : j.2 = reference <;>
      simp [hiRef, hjRef, half]
  unfold rotatedMeasurement
  rw [measured, PMF.map_comp]
  congr 1
  funext b
  have ref : (Density.basis (basis b)).discardFirst = Density.basis reference := by
    dsimp only [basis]
    rw [← tensor_basis]
    apply Subtype.ext
    simp [Density.discardFirst, Density.tensor, partialTraceLeft_kronecker,
      (Density.basis (bit b)).property.trace_eq_one]
  simp [ref]

private theorem exact_rotated_zero {R : Type} [Fintype R] [DecidableEq R] (reference : R) :
    rotatedCode.exact two rfl (Density.basis (bit false, reference)) =
      (PMF.uniformOfFintype Bool).map fun b =>
        (bit b, Density.basis ((Fin.elim0 : QWord 0), reference)) := by
  change ((rotatedMeasurement (PrimitiveCode.gridAngle 2 (1 : Fin (2 ^ 2)))
    (Density.basis (bit false, reference))).map _) = _
  rw [rotated_measurement_zero, PMF.map_comp]
  simp [Function.comp_def, tensor_basis]

/-- On the zero basis state, designating the zero ancilla gives a deterministic bit, while the
exact rotated outcome is fair. Their classical outcome alone gives the precision lower bound. -/
theorem selected_read_error_at_least_half (ε : ℝ)
    (valid : rotatedCode.HasError two rfl (selectedRead false) ε) : 1 / 2 ≤ ε := by
  classical
  let retained : QWord 0 × Unit := (Fin.elim0, ())
  let post := Density.basis retained
  let output := fun b => (bit b, post)
  let score := fun law : PMF Bool => PrimitiveCode.recordedState (law.map output)
  have diagonalMass (law : PMF Bool) (b : Bool) :
      (score law (bit b, retained) (bit b, retained)).re = (law b).toReal := by
    have injective : Function.Injective output := fun _ _ h => congrArg (fun x => x.1 0) h
    unfold score PrimitiveCode.recordedState
    rw [Matrix.of_apply, ite_eq_left rfl, tsum_eq_single post]
    · change ((((law.map output) (output b)).toReal : ℂ) * post.val retained retained).re = _
      rw [Cslib.Probability.PMF.map_apply_of_injective law injective b]
      simp [post, basis_entry]
    · intro state distinct
      have zeroMass : (law.map output) (bit b, state) = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).2
        intro inside
        rw [PMF.mem_support_map_iff] at inside
        obtain ⟨_, _, hw⟩ := inside
        exact distinct (congrArg Prod.snd hw).symm
      simp [zeroMass]
  let Index := QWord 1 × (QWord 0 × Unit)
  let points : Bool ≃ Index :=
    ⟨fun b => (bit b, retained), fun x => x.1 0, fun _ => rfl,
      fun x => Prod.ext (funext fun i => congrArg x.1 (Fin.eq_zero i).symm) (Subsingleton.elim _ _)⟩
  have distance := (POVM.basis : POVM Index Index).half_sum_abs_densityProb_sub_le_traceDistance
    (score (PMF.pure false)) (score (PMF.uniformOfFintype Bool))
  simp only [POVM.densityProb_basis] at distance
  rw [← points.sum_comp] at distance
  change (1 / 2 : ℝ) * ∑ b : Bool,
      |(score (PMF.pure false) (bit b, retained) (bit b, retained)).re -
        (score (PMF.uniformOfFintype Bool) (bit b, retained) (bit b, retained)).re| ≤ _ at distance
  simp_rw [diagonalMass, uniform_bit_mass] at distance
  norm_num [Fintype.sum_bool, PMF.pure_apply] at distance
  have supported : (Density.basis (bit false, ())).SupportedOn
      {x | x.1 ∈ rotatedCode.inputBasis two rfl} := by
    intro i j outside
    simp [rotatedCode, PrimitiveCode.inputBasis] at outside
  have error := valid Unit (Density.basis (bit false, ())) supported
  rw [CircuitImplementation.run, selected_read_law, PMF.pure_map, exact_rotated_zero] at error
  change traceDistance (PrimitiveCode.recordedState (PMF.pure (bit false, post)))
    (score (PMF.uniformOfFintype Bool)) ≤ ε at error
  have exactScore : PrimitiveCode.recordedState (PMF.pure (bit false, post)) =
      score (PMF.pure false) := by simp [score, output, PMF.pure_map]
  rw [exactScore] at error
  exact distance.trans error

private theorem exact_placed_rotated_zero :
    rotatedCode.placeExact two (oneWire 0) (Density.basis (bit false)) =
      (PMF.uniformOfFintype Bool).map fun b => (bit b, Density.basis (bit false)) := by
  classical
  let e := splitEquiv (oneWire (0 : Fin 1))
  let reference := (e (bit false)).2
  have splitZero : e (bit false) = (bit false, reference) := rfl
  have restoreZero : (rotatedCode.restore (Density.basis (Fin.elim0, reference))).reindex e =
      Density.basis (bit false) := by
    have ref : (Density.basis ((Fin.elim0 : QWord 0), reference)).discardFirst =
        Density.basis reference := by
      rw [← tensor_basis]
      apply Subtype.ext
      simp [Density.discardFirst, Density.tensor, partialTraceLeft_kronecker,
        (Density.basis (Fin.elim0 : QWord 0)).property.trace_eq_one]
    change ((Density.basis (bit false)).tensor
      (Density.basis ((Fin.elim0 : QWord 0), reference)).discardFirst).reindex e = _
    rw [ref, tensor_basis, reindex_basis, ← splitZero, Equiv.symm_apply_apply]
  unfold PrimitiveCode.placeExact PrimitiveCode.placeRun
  change (rotatedCode.exact two rfl ((Density.basis (bit false)).reindex e.symm)).map _ = _
  rw [reindex_basis, Equiv.symm_symm, splitZero, exact_rotated_zero, PMF.map_comp]
  change (PMF.uniformOfFintype Bool).map (fun b =>
    (bit b, (rotatedCode.restore (Density.basis (Fin.elim0, reference))).reindex e)) = _
  simp only [restoreZero]

private theorem placed_selected_read (fromInput b : Bool) :
    rotatedCode.placeRun (oneWire 0) (selectedRead fromInput).runWithRecord (Density.basis (bit b)) =
      PMF.pure (([false, b], bit (fromInput && b)), Density.basis (bit false)) := by
  classical
  let wires := (oneWire 0 : Fin 1 ↪ Fin 1)
  let e := splitEquiv wires
  have hin (v : Bool) : (e (bit v)).1 = bit v := rfl
  have hout : (e (bit b)).2 = (e (bit false)).2 := by
    funext j
    exact (j.2 ⟨0, Subsingleton.elim _ _⟩).elim
  have hsplit : e (bit b) = (bit b, (e (bit b)).2) := Prod.ext (hin b) rfl
  unfold PrimitiveCode.placeRun
  change ((selectedRead fromInput).runWithRecord ((Density.basis (bit b)).reindex e.symm)).map _ = _
  rw [reindex_basis, Equiv.symm_symm, hsplit, selected_read_law, PMF.pure_map]
  change PMF.pure (([false, b], bit (fromInput && b)), ((Density.basis (bit false)).tensor
    (Density.basis ((Fin.elim0 : QWord 0), (e (bit b)).2)).discardFirst).reindex e) = _
  have href : (Density.basis ((Fin.elim0 : QWord 0), (e (bit b)).2)).discardFirst =
      Density.basis (e (bit b)).2 := by
    rw [← tensor_basis]
    apply Subtype.ext
    simp [Density.discardFirst, Density.tensor, partialTraceLeft_kronecker,
      (Density.basis (Fin.elim0 : QWord 0)).property.trace_eq_one]
  have hrest : e (bit false) = (bit false, (e (bit b)).2) := Prod.ext (hin false) hout.symm
  rw [href, tensor_basis, reindex_basis, ← hrest, Equiv.symm_apply_apply]

/-- Run the probe on a basis state when the selector installs `selectedRead` at the rotated call. -/
theorem schedule_probe_implemented_basis {α : Type} (finish : Bool → α)
    (select : CircuitSchedule 2 2) (b fromInput : Bool)
    (step : ℕ) (history record : List Bool)
    (selects : select (step + 1) (history ++ [b]) rotatedCode = selectedRead fromInput) :
    (scheduleProbe.bind (fun bit => .done (finish bit))).runImplemented select
        (Density.basis (bit b)) step history record =
      PMF.pure (history ++ [b, fromInput && b], record ++ [b, false, b],
        finish (fromInput && b), Density.basis (bit false)) := by
  classical
  simp only [scheduleProbe, Program.measureBit]
  change ((Density.basis (bit b)).measure (fun w => w 0)).bind _ = _
  rw [measure_basis, PMF.pure_bind]
  simp only [Program.bind, Program.measureRotated, Program.runImplemented]
  have placed := placed_selected_read fromInput b
  simp only [rotatedCode] at selects placed
  rw [selects, placed, PMF.pure_bind]
  simp [List.append_assoc, bit, List.ofFn_succ]

/-- The exact rotated call on the probe's initial zero state gives a fair output bit. -/
theorem schedule_probe_exact_basis {α : Type} (finish : Bool → α) :
    (⟨1, scheduleProbe.bind (fun b => .done (finish b))⟩ : Procedure 2 2 α).runExact two =
      (PMF.uniformOfFintype Bool).map fun b => ([false, b], finish b) := by
  classical
  unfold Procedure.runExact Procedure.initialState Program.runExact
  change ((Density.basis (bit false)).measure (fun w => w 0) |>.bind _).map _ = _
  rw [measure_basis, PMF.pure_bind]
  simp only [Program.bind, Program.measureRotated, Program.runWith]
  change ((rotatedCode.placeExact two (oneWire 0) (Density.basis (bit false))).bind _).map _ = _
  rw [exact_placed_rotated_zero, PMF.bind_map, PMF.map_bind]
  simp [PMF.map, Function.comp_def, bit, List.ofFn_succ]

private theorem scheduled_program_basis (b : Bool) :
    scheduleProbe.runImplemented selectedSchedule (Density.basis (bit b)) 0 [] [] =
      PMF.pure ([b, b], [b, false, b], b, Density.basis (bit false)) := by
  cases b
  · exact schedule_probe_implemented_basis id selectedSchedule false false 0 [] [] rfl
  · exact schedule_probe_implemented_basis id selectedSchedule true true 0 [] [] rfl

/-- The controller sees the designated outcome and the full record also logs the ancilla
measurement in chronological order. Each performed measurement occurs once. -/
theorem installed_implementation :
    (⟨1, scheduleProbe⟩ : Procedure 2 2 Bool).runWithSchedule two (.implemented selectedSchedule) =
      PMF.pure ([false, false], false) ∧
    (⟨1, scheduleProbe⟩ : Procedure 2 2 Bool).runWithScheduleRecorded two (.implemented selectedSchedule) =
      PMF.pure ([false, false, false], false) ∧
    scheduleProbe.runImplemented selectedSchedule (Density.basis (bit true)) 0 [] [] =
      PMF.pure ([true, true], [true, false, true], true, Density.basis (bit false)) := by
  refine ⟨?_, ?_, scheduled_program_basis true⟩
  · unfold Procedure.runWithSchedule
    change (scheduleProbe.runImplemented selectedSchedule (Density.basis (bit false)) 0 [] []).map _ = _
    rw [scheduled_program_basis, PMF.pure_map]
  · unfold Procedure.runWithScheduleRecorded
    change (scheduleProbe.runImplemented selectedSchedule (Density.basis (bit false)) 0 [] []).map _ = _
    rw [scheduled_program_basis, PMF.pure_map]

set_option backward.isDefEq.respectTransparency false in
private theorem phase_preserves_true_basis :
    (Density.basis (bit true)).applyUnitary ((PaperGate.t 0).matrix (n := 1)
      (by simp [PaperGate.WellFormed])) =
      Density.basis (bit true) := by
  let phase := Complex.exp (Complex.I * (Real.pi / 4))
  have column (word : QWord 1) :
      ((PaperGate.t 0).matrix (n := 1) (by simp [PaperGate.WellFormed])).val word (bit true) =
        if word = bit true then phase else 0 := by
    have covered (i : Fin 1) : ∃ j, (oneWire (0 : Fin 1)) j = i := ⟨0, (Fin.eq_zero i).symm⟩
    simp only [PaperGate.matrix.eq_def]
    rw [place_apply, ite_eq_left (fun i hi => (hi (covered i)).elim), Gate.phaseT_apply]
    change (if word 0 = true then phase else 0) = _
    have readsTrue : word 0 = true ↔ word = bit true :=
      ⟨fun h => funext fun i => (congrArg word (Fin.eq_zero i)).trans h, fun h => congrFun h 0⟩
    rw [if_congr readsTrue rfl rfl]
  have unit : phase * (starRingEnd ℂ) phase = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm]
    have normPhase : ‖phase‖ = 1 := by
      rw [show phase = Complex.exp (↑(Real.pi / 4) * Complex.I) by
        simp [phase, Complex.ofReal_div, mul_comm]]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [normPhase]
  apply Subtype.ext
  ext i j
  rw [apply_basis_entry, column, column, basis_entry]
  by_cases hi : i = bit true <;> by_cases hj : j = bit true <;> simp [hi, hj, unit]

/-- A T gate preserves the input density but moves the rotated call from step 1 to step 2.
The general selector changes the designated outcome from the input bit to the zero ancilla. -/
private theorem shifted_schedule_probe :
    let shifted := (Program.applyGate (.t 0) (by simp [PaperGate.WellFormed]) :
      Program 2 2 1 Unit).bind fun _ => scheduleProbe
    let controller := fun (history, _, output, _) => (history, output)
    ((shifted.runImplemented selectedSchedule (Density.basis (bit true)) 0 [] []).map controller) ≠
      ((scheduleProbe.runImplemented selectedSchedule (Density.basis (bit true)) 0 [] []).map controller) := by
  dsimp only
  change (((scheduleProbe.bind (fun b => .done (id b))).runImplemented selectedSchedule
    ((Density.basis (bit true)).applyUnitary ((PaperGate.t 0).matrix
      (by simp [PaperGate.WellFormed]))) 1 [] []).map _) ≠ _
  rw [phase_preserves_true_basis,
    schedule_probe_implemented_basis id selectedSchedule true false 1 [] [] rfl,
    scheduled_program_basis, PMF.pure_map, PMF.pure_map]
  intro same
  have mass := congrArg (fun law : PMF (List Bool × Bool) => law ([true, false], false)) same
  simp at mass

private def leafWidthProbe : Procedure 2 2 (List Bool) :=
  ⟨1, .measure 0 fun b => .done (if b then [false, true] else [false])⟩

set_option backward.isDefEq.respectTransparency false in
/-- An exact branch of zero probability still contributes a leaf to the width condition. -/
private theorem width_checks_every_leaf :
    leafWidthProbe.runExact two = PMF.pure ([false], [false]) ∧
      ¬ leafWidthProbe.program.AllLeaves (fun output => output.length ≤ 1) := by
  constructor
  · simp only [leafWidthProbe, Procedure.runExact, Procedure.initialState, Program.runExact,
      Program.runWith]
    rw [measure_basis (fun w : QWord 1 => w 0) (fun _ => false), PMF.pure_bind, PMF.pure_map]
    rfl
  · intro h
    have htrue : [false, true].length ≤ 1 := h true
    exact (by decide : ¬ [false, true].length ≤ 1) htrue

def fourierProbe : Program 2 2 2 Unit :=
  .primitive .fourier (Function.Embedding.refl (Fin 2)) fun _ => .done ()

private def fourierSchedule (fourier : CircuitImplementation 2 2 0) : CircuitSchedule 2 2 :=
  fun step history {_ _ _} code => match code with
    | .fourier => fourier
    | other => selectedSchedule step history other

/-- The program checks the circuit selected for its Fourier call at the prescribed precision. -/
private theorem scheduled_fourier_error :
    fourierProbe.ImplementationsHaveError two (.implemented (fourierSchedule hadamardImplementation)) 0 0 [] ∧
    ¬ fourierProbe.ImplementationsHaveError two
      (.implemented (fourierSchedule (identityImplementation 2))) 0 0 [] :=
  ⟨⟨hadamard_has_zero_error, fun _ => trivial⟩, fun h => identity_has_nonzero_fourier_error h.1⟩

theorem fourier_support_iff (w : QWord 2) :
    fourierProbe.SupportedCalls three (Density.basis w) ↔ w ∈ groupBasis fitThree := by
  classical
  let wires := Function.Embedding.refl (Fin 2)
  let e := splitEquiv wires
  let allowed : Set (QWord 2 × OutsideWires wires) := {x | x.1 ∈ groupBasis fitThree}
  change ((Density.basis w).reindex e.symm).SupportedOn allowed ∧ _ ↔ _
  rw [reindex_basis, Equiv.symm_symm]
  have hin : e w ∈ allowed ↔ w ∈ groupBasis fitThree := Iff.rfl
  constructor
  · intro hs
    by_contra hn
    have hzero := hs.1 (e w) (e w) (Or.inl (fun h => hn (hin.1 h)))
    simp [basis_entry] at hzero
  · intro hw
    refine ⟨?_, fun _ _ => trivial⟩
    intro i j ho
    rw [basis_entry]
    split_ifs with hsame
    · exact (ho.elim (fun h => h (hsame.1 ▸ hin.2 hw)) (fun h => h (hsame.2 ▸ hin.2 hw))).elim
    · rfl

theorem supported_fourier_calls :
    fourierProbe.SupportedCalls three (Density.basis (groupEncoding fitThree 2)) ∧
    ¬ fourierProbe.SupportedCalls three (Density.basis outside) :=
  ⟨(fourier_support_iff _).2 ⟨2, rfl⟩, fun h =>
    three_excludes_unused_word ((fourier_support_iff _).1 h)⟩

theorem operation_generator_framing :
    encOperationGeneratorInput (two.pp, 3) =
      encProd Cslib.Encoding.encBits Turing.MultiTapeTM.encUnary (two.pp, 3) ∧
    encOperationGeneratorInput (two.pp, 3) ≠ encOperationGeneratorInput (two.pp, 2) := by
  exact ⟨rfl, fun h => by have hinput := encOperationGeneratorInput.injective h; cases hinput⟩

end Program

open Turing.MultiTapeTM

theorem operation_generator_at_two (F : ActionFamily)
    (correct : {b : ℕ} → GroupAction b → List Bool → ℝ → Prop)
    (h : F.HasOperationGenerator correct) :
    let D := F.description 2 (by decide)
    ∃ (generate : (List Bool × ℕ) → List Bool) (time space : (List Bool × ℕ) → ℕ)
      (bound : Polynomial ℕ),
      ComputableInTimeAndSpace generate encOperationGeneratorInput Cslib.Encoding.encBits time space ∧
      time (D.pp, 3) ≤ bound.eval 5 ∧ correct D (generate (D.pp, 3)) (1 / 8) := by
  obtain ⟨generate, time, space, bound, hmachine, hcert⟩ := h
  refine ⟨generate, time, space, bound, hmachine, ?_⟩
  simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using hcert 2 (by decide) 3

theorem fourier_generator_at_two (F : ActionFamily) (h : F.HasOperations) :
    let D := F.description 2 (by decide)
    ∃ (generate : (List Bool × ℕ) → List Bool) (time space : (List Bool × ℕ) → ℕ)
      (I : CircuitImplementation 2 2 0),
      ComputableInTimeAndSpace generate encOperationGeneratorInput Cslib.Encoding.encBits time space ∧
      I.encode = generate (D.pp, 3) ∧
      (PrimitiveCode.fourier : PrimitiveCode 2 D.pointBits 2 2 0).HasError D rfl I (1 / 8) := by
  obtain ⟨generate, time, space, _, hmachine, hcert⟩ := h.1
  obtain ⟨I, hword, herror⟩ := (hcert 2 (by decide) 3).2
  exact ⟨generate, time, space, I, hmachine, hword,
    by simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using herror⟩

theorem coherent_generator_at_two (F : ActionFamily) (h : F.HasOperations) :
    let D := F.description 2 (by decide)
    let n := 2 + D.pointBits + D.pointBits
    ∃ (generate : (List Bool × ℕ) → List Bool) (time space : (List Bool × ℕ) → ℕ)
      (I : CircuitImplementation n n 0),
      ComputableInTimeAndSpace generate encOperationGeneratorInput Cslib.Encoding.encBits time space ∧
      I.encode = generate (D.pp, 3) ∧
      (PrimitiveCode.action : PrimitiveCode 2 D.pointBits n n 0).HasError D rfl I (1 / 8) := by
  obtain ⟨generate, time, space, _, hmachine, hcert⟩ := h.2
  obtain ⟨I, hword, herror⟩ := (hcert 2 (by decide) 3).2
  exact ⟨generate, time, space, I, hmachine, hword,
    by simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using herror⟩

end LevelledHE.Sanity.P2.Procedures

end
