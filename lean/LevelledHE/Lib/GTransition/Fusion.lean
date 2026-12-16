module

public import LevelledHE.Defs.G.TransitionLaws
public import LevelledHE.Sanity.P2.Quantum
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LevelledHE.Lib.GTransition

open Cslib Cslib.Probability Cslib.Quantum LevelledHE.P2 Matrix
open scoped Kronecker

noncomputable def phaseAmplitude (φ : ℝ) (bit : Bool) : ℂ :=
  if bit then turnPhase φ else 1

private theorem phaseAmplitude_add (φ ψ : ℝ) (b : Bool) :
    phaseAmplitude (φ + ψ) b = phaseAmplitude φ b * phaseAmplitude ψ b := by
  cases b
  · simp [phaseAmplitude]
  · simp only [phaseAmplitude, ↓reduceIte, turnPhase, ← Complex.exp_add]
    congr 1
    push_cast
    ring

private theorem phaseAmplitude_conj (φ : ℝ) (bit : Bool) :
    star (phaseAmplitude φ bit) = phaseAmplitude (-φ) bit := by
  cases bit
  · simp [phaseAmplitude]
  · unfold phaseAmplitude turnPhase
    simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring

private theorem phaseAmplitude_unit (φ : ℝ) (bit : Bool) :
    phaseAmplitude φ bit * star (phaseAmplitude φ bit) = 1 := by
  rw [phaseAmplitude_conj, ← phaseAmplitude_add, add_neg_cancel]
  cases bit <;> simp [phaseAmplitude, turnPhase]

private theorem phaseAmplitude_xor (φ : ℝ) (bit x y : Bool) :
    phaseAmplitude φ (bit ^^ x) * star (phaseAmplitude φ (bit ^^ y)) =
      phaseAmplitude (fusionSign bit φ) x * star (phaseAmplitude (fusionSign bit φ) y) := by
  have h := phaseAmplitude_unit φ true
  have hneg := phaseAmplitude_unit (-φ) true
  have hc := phaseAmplitude_conj φ true
  have hcneg := phaseAmplitude_conj (-φ) true
  cases bit <;> cases x <;> cases y <;> simp_all [fusionSign, phaseAmplitude]

private theorem unitary_ket_entry {I : Type*} [Fintype I] [DecidableEq I]
    (U : unitaryGroup I ℂ) (x y : I) : (unitaryEquiv U (ket x)).ofLp y = U.val y x := by
  simp [Matrix.mulVec, dotProduct]

/-- The entries of the plus equatorial density matrix in the computational basis. -/
theorem equatorialDensity_entry (φ : ℝ) (x y : QWord 1) :
    (equatorialDensity φ).val x y =
      phaseAmplitude φ (x 0) * star (phaseAmplitude φ (y 0)) / 2 := by
  have invSquare : ((↑(Real.sqrt 2))⁻¹ : ℂ) * ((↑(Real.sqrt 2))⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have amp (w : QWord 1) :
      (equatorial φ false).ofLp w = phaseAmplitude φ (w 0) * ((↑(Real.sqrt 2))⁻¹ : ℂ) := by
    rw [equatorial]
    rw [unitary_ket_entry]
    change (diagonal (fun x : QWord 1 => phaseAmplitude φ (x 0)) * Gate.hadamard.val) w
      (fun _ => false) = _
    rw [diagonal_mul, Gate.hadamard_apply]
    simp
  change pureState (equatorial φ false) x y = _
  rw [pureState_apply, amp, amp, star_mul, show star ((↑(Real.sqrt 2))⁻¹ : ℂ) =
    ((↑(Real.sqrt 2))⁻¹ : ℂ) by simp]
  calc
    _ = (phaseAmplitude φ (x 0) * star (phaseAmplitude φ (y 0))) *
        (((↑(Real.sqrt 2))⁻¹ : ℂ) * ((↑(Real.sqrt 2))⁻¹ : ℂ)) := by ring
    _ = _ := by rw [invSquare]; ring

theorem equatorialDensity_turnPhase_congr {φ ψ : ℝ} (h : turnPhase φ = turnPhase ψ) :
    equatorialDensity φ = equatorialDensity ψ := by
  apply Subtype.ext
  ext x y
  simp only [equatorialDensity_entry, phaseAmplitude, h]

theorem turnPhase_add (φ ψ : ℝ) : turnPhase (φ + ψ) = turnPhase φ * turnPhase ψ :=
  phaseAmplitude_add φ ψ true

theorem turnPhase_neg (φ : ℝ) : turnPhase (-φ) = star (turnPhase φ) :=
  (phaseAmplitude_conj φ true).symm

private theorem update_eq {n : ℕ} (w : Fin n) (x y : QWord n) (b : Bool) :
    y = Function.update x w b ↔ y w = b ∧ (∀ j, j ≠ w → y j = x j) := by
  constructor
  · rintro rfl
    simp [Function.update]
  · rintro ⟨atWire, offWire⟩
    funext j
    by_cases h : j = w
    · simpa [h] using atWire
    · simpa [Function.update_of_ne h] using offWire j h

private def cnotPermutation {n : ℕ} (wires : Fin 2 ↪ Fin n) : Equiv.Perm (QWord n) :=
  Function.Involutive.toPerm
    (fun x => Function.update x (wires 1) (x (wires 1) ^^ x (wires 0))) (by
      intro x
      funext j
      by_cases h : j = wires 1
      · subst j
        simp
      · simp [Function.update_of_ne h])

private theorem placedCnotColumn {n : ℕ} (wires : Fin 2 ↪ Fin n) (x y : QWord n) :
    (place wires Gate.cnot).val y x = if y = cnotPermutation wires x then 1 else 0 := by
  have hu : cnotPermutation wires x = Function.update x (wires 1) (x (wires 1) ^^ x (wires 0)) := rfl
  simp only [place_apply, hu, update_eq]
  unfold Gate.cnot Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  change (if ∀ j, (¬∃ i, wires i = j) → y j = x j then
    (if y ∘ wires = Function.update (x ∘ wires) 1 ((x ∘ wires) 1 ^^ (x ∘ wires) 0) then 1 else 0)
    else 0) = _
  have localEq : (y ∘ wires) = Function.update (x ∘ wires) 1 ((x ∘ wires) 1 ^^ (x ∘ wires) 0) ↔
      y (wires 1) = (x (wires 1) ^^ x (wires 0)) ∧ y (wires 0) = x (wires 0) := by
    constructor
    · intro h
      exact ⟨congrFun h 1, congrFun h 0⟩
    · rintro ⟨h1, h0⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
  simp only [localEq]
  have off : (∀ j, j ≠ wires 1 → y j = x j) ↔
      y (wires 0) = x (wires 0) ∧ (∀ j, (¬∃ i, wires i = j) → y j = x j) := by
    constructor
    · intro h
      refine ⟨h _ (fun eq => (by decide : (0 : Fin 2) ≠ 1) (wires.injective eq)), ?_⟩
      exact fun j hj => h j (fun eq => hj ⟨1, eq.symm⟩)
    · rintro ⟨h₀, h⟩ j hj
      by_cases h0 : wires 0 = j
      · rwa [← h0]
      · apply h j
        rintro ⟨i, hi⟩
        fin_cases i
        · exact h0 hi
        · exact hj hi.symm
  simp only [off]
  aesop

theorem apply_permutation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) (U : unitaryGroup I ℂ) (perm : Equiv.Perm I)
    (entry : ∀ y x, U.val y x = if y = perm x then 1 else 0) :
    ρ.applyUnitary U = ρ.reindex perm.symm := by
  apply Subtype.ext
  ext i j
  have charge (x k : I) : x = perm k ↔ perm.symm x = k := by
    rw [Equiv.symm_apply_eq]
  have left (x y : I) : (U.val * ρ.val) x y = ρ.val (perm.symm x) y := by
    simp only [Matrix.mul_apply, entry, charge, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  change (U.val * ρ.val * star U.val) i j = ρ.val (perm.symm i) (perm.symm j)
  simp only [Matrix.mul_apply, left, Matrix.star_apply, entry, charge,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- Place a control and target in the indicated order beside the independent outside state. -/
noncomputable def fusionPlacement {n : ℕ} (wires : Fin 2 ↪ Fin n)
    (outside : Density (OutsideWires wires)) (control target : Density (QWord 1)) : Density (QWord n) :=
  (((control.tensor target).reindex (splitWord 1 1)).tensor outside).reindex (splitEquiv wires)

private theorem fusionPlacement_entry {n : ℕ} (wires : Fin 2 ↪ Fin n)
    (outside : Density (OutsideWires wires)) (control target : Density (QWord 1)) (x y : QWord n) :
    (fusionPlacement wires outside control target).val x y =
      control.val (fun _ => x (wires 0)) (fun _ => y (wires 0)) *
      target.val (fun _ => x (wires 1)) (fun _ => y (wires 1)) *
      outside.val (fun j => x j.val) (fun j => y j.val) := by
  let e := splitWord 1 1
  have split (z : QWord n) : e (z ∘ wires) = ((fun _ => z (wires 0)), (fun _ => z (wires 1))) := by
    ext j <;> rw [Fin.eq_zero j] <;> rfl
  unfold fusionPlacement Density.reindex Density.tensor
  simp only [submatrix_apply]
  change control.val (e (x ∘ wires)).1 (e (y ∘ wires)).1 *
    target.val (e (x ∘ wires)).2 (e (y ∘ wires)).2 * _ = _
  rw [split x, split y]
  rfl

/-- CNOT and a target measurement fuse two independently prepared equatorial qubits.
The outcome is uniform and the target becomes its computational basis state. -/
theorem measure_placedFusion {n : ℕ} (wires : Fin 2 ↪ Fin n)
    (outside : Density (OutsideWires wires)) (φ ψ : ℝ) :
    ((fusionPlacement wires outside (equatorialDensity φ) (equatorialDensity ψ)).applyUnitary
      (place wires Gate.cnot)).measure (fun x => x (wires 1)) =
      (PMF.uniformOfFintype Bool).map (fun bit =>
        (bit, fusionPlacement wires outside (equatorialDensity (φ + fusionSign bit ψ))
          (Density.basis (fun _ => bit)))) := by
  classical
  apply LevelledHE.Sanity.P2.Quantum.measure_of_branches
  intro bit
  ext x y
  rw [classicalDensityBranch_apply, apply_permutation _ _ (cnotPermutation wires) (fun y x => placedCnotColumn wires x y),
    Matrix.smul_apply, Cslib.Probability.PMF.uniformOfFintype_apply, fusionPlacement_entry]
  change (if x (wires 1) = bit ∧ y (wires 1) = bit then
    (fusionPlacement wires outside (equatorialDensity φ) (equatorialDensity ψ)).val
      ((cnotPermutation wires).symm x) ((cnotPermutation wires).symm y) else 0) = _
  have distinct : wires 0 ≠ wires 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (wires.injective h)
  have atControl (w : QWord n) : (cnotPermutation wires).symm w (wires 0) = w (wires 0) :=
    Function.update_of_ne distinct ..
  have atTarget (w : QWord n) : (cnotPermutation wires).symm w (wires 1) =
      (w (wires 1) ^^ w (wires 0)) := Function.update_self ..
  have atOutside (w : QWord n) (j : {j : Fin n // ¬∃ i, wires i = j}) :
      (cnotPermutation wires).symm w j.val = w j.val :=
    Function.update_of_ne (fun h => j.property ⟨1, h.symm⟩) ..
  simp only [fusionPlacement_entry, equatorialDensity_entry, atControl, atTarget, atOutside,
    LevelledHE.Sanity.P2.Quantum.basis_entry]
  have wordEq (v b : Bool) : (fun _ : Fin 1 => v) = (fun _ : Fin 1 => b) ↔ v = b := by
    constructor
    · exact fun h => congrFun h 0
    · rintro rfl
      rfl
  simp only [wordEq]
  by_cases h : x (wires 1) = bit ∧ y (wires 1) = bit
  · simp only [h, phaseAmplitude_xor, phaseAmplitude_add, star_mul]
    norm_num [ENNReal.toReal_inv, Algebra.smul_def]
    ring
  · simp [h]

/-- A CNOT in the paper gate syntax acts on the two ordered placement wires. -/
theorem cnot_matrix_eq {n : ℕ} (wires : Fin 2 ↪ Fin n)
    (valid : (PaperGate.cnot (wires 0) (wires 1)).WellFormed n) :
    (PaperGate.cnot (wires 0) (wires 1)).matrix valid = place wires Gate.cnot := by
  simp only [PaperGate.matrix.eq_def]
  apply congrArg (fun w : Fin 2 ↪ Fin n => place w Gate.cnot)
  apply Function.Embedding.ext
  intro i
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The fusion step under any primitive interpretation, expressed with the controller prefix.
Neither CNOT nor its target measurement requires a primitive. -/
theorem fusionStep_runWith {b width n : ℕ} (execute : RunPrimitive b width n)
    (wires : Fin 2 ↪ Fin n) (outside : Density (OutsideWires wires)) (φ ψ : ℝ)
    (distinct : wires 0 ≠ wires 1) (step : ℕ) (history : List Bool) :
    (fusionStep (wires 0) (wires 1) distinct).runWith execute
      (fusionPlacement wires outside (equatorialDensity φ) (equatorialDensity ψ)) step history =
      (PMF.uniformOfFintype Bool).map (fun bit =>
        (history ++ [bit], bit, fusionPlacement wires outside
          (equatorialDensity (φ + fusionSign bit ψ)) (Density.basis (fun _ => bit)))) := by
  change (((fusionPlacement wires outside (equatorialDensity φ) (equatorialDensity ψ)).applyUnitary
    ((PaperGate.cnot (wires 0) (wires 1)).matrix _)).measure (fun x => x (wires 1))).bind
      (fun (bit, post) => PMF.pure (history ++ [bit], bit, post)) = _
  rw [cnot_matrix_eq wires, measure_placedFusion, PMF.bind_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The exact single-fusion law with the signed header update of Phase. -/
theorem placedFusion_runExact {b n : ℕ} (D : LevelledHE.G.GroupAction b)
    (wires : Fin 2 ↪ Fin n) (outside : Density (OutsideWires wires)) (φ ψ : ℝ)
    (h₀ ξ : D.Group) (distinct : wires 0 ≠ wires 1) :
    let step : Program b D.pointBits n D.Group := do
      let z ← fusionStep (wires 0) (wires 1) distinct
      pure (h₀ + fusionSign z ξ)
    step.runExact D.toGroupAction (fusionPlacement wires outside (equatorialDensity φ) (equatorialDensity ψ)) =
      (ProbComp.eval (ProbComp.uniform Bool)).map fun z =>
        ([z], h₀ + fusionSign z ξ, fusionPlacement wires outside
          (equatorialDensity (φ + fusionSign z ψ)) (Density.basis (fun _ => z))) := by
  change (((fusionPlacement wires outside (equatorialDensity φ) (equatorialDensity ψ)).applyUnitary
    ((PaperGate.cnot (wires 0) (wires 1)).matrix _)).measure (fun x => x (wires 1))).bind
      (fun (bit, post) => PMF.pure ([bit], h₀ + fusionSign bit ξ, post)) = _
  rw [cnot_matrix_eq wires, measure_placedFusion, PMF.bind_map, ProbComp.eval_uniform]
  rfl

private theorem fusionPlacement_refl (control target : Density (QWord 1)) :
    fusionPlacement (Function.Embedding.refl (Fin 2)) (Density.basis (fun _ => false)) control target =
      (control.tensor target).reindex (splitWord 1 1) := by
  classical
  apply Subtype.ext
  ext x y
  rw [fusionPlacement_entry, LevelledHE.Sanity.P2.Quantum.basis_entry]
  have eq (z : QWord 2) : (fun j : {j : Fin 2 // ¬∃ i, Function.Embedding.refl (Fin 2) i = j} =>
      z j.val) = (fun _ => false) := by
    funext j
    exact (j.property ⟨j.val, rfl⟩).elim
  simp only [eq x, eq y, true_and, ite_true, mul_one]
  have split (z : QWord 2) : splitWord 1 1 z = ((fun _ => z 0), (fun _ => z 1)) := by
    ext j <;> rw [Fin.eq_zero j] <;> rfl
  change control.val _ _ * target.val _ _ = control.val (splitWord 1 1 x).1 (splitWord 1 1 y).1 *
    target.val (splitWord 1 1 x).2 (splitWord 1 1 y).2
  rw [split x, split y]
  rfl

/-- The same measurement law on a register containing just the two qubits. -/
theorem measure_fusion (φ ψ : ℝ) :
    (((equatorialDensity φ).tensor (equatorialDensity ψ)).reindex (splitWord 1 1) |>.applyUnitary
      ((PaperGate.cnot 0 1).matrix (by unfold PaperGate.WellFormed; decide))).measure
      (fun x => x (1 : Fin 2)) =
      (ProbComp.eval (ProbComp.uniform Bool)).map (fun bit =>
        (bit, ((equatorialDensity (φ + fusionSign bit ψ)).tensor
          (Density.basis (fun _ => bit))).reindex (splitWord 1 1))) := by
  rw [ProbComp.eval_uniform]
  have h := measure_placedFusion (Function.Embedding.refl (Fin 2)) (Density.basis (fun _ => false)) φ ψ
  rw [fusionPlacement_refl] at h
  simp only [fusionPlacement_refl] at h
  have gateEq : (PaperGate.cnot 0 1).matrix (by unfold PaperGate.WellFormed; decide) =
      place (Function.Embedding.refl (Fin 2)) Gate.cnot :=
    cnot_matrix_eq (Function.Embedding.refl (Fin 2)) (by change 0 < 2 ∧ 1 < 2 ∧ (0 : ℕ) ≠ 1; decide)
  rw [gateEq]
  exact h

/-- The control phase is a tensor factor of the two-qubit post-measurement state. -/
theorem fusion_post_hasPhase (φ : ℝ) (bit : Bool) :
    WireHasPhase (0 : Fin 2) φ
      (((equatorialDensity φ).tensor (Density.basis (fun _ => bit))).reindex (splitWord 1 1)) := by
  classical
  refine ⟨Density.basis (fun _ => bit), ?_⟩
  apply Subtype.ext
  ext x y
  let e := splitEquiv (oneWire (0 : Fin 2))
  have left (z : QWord 1 × OutsideWires (oneWire (0 : Fin 2))) :
      (splitWord 1 1 (e.symm z)).1 = z.1 := by
    funext i
    rw [Fin.eq_zero i]
    exact splitEquiv_symm_apply_wire (oneWire (0 : Fin 2)) z.1 z.2 0
  let atOne : {j : Fin 2 // ¬∃ i, oneWire (0 : Fin 2) i = j} := ⟨1, by decide⟩
  have h₁ (z : QWord 1 × OutsideWires (oneWire (0 : Fin 2))) :
      (splitWord 1 1 (e.symm z)).2 = (fun _ => bit) ↔ z.2 = (fun _ => bit) := by
    have atTarget : (e.symm z) 1 = z.2 atOne :=
      splitEquiv_symm_apply_of_not (oneWire (0 : Fin 2)) z.1 z.2 1 atOne.property
    constructor
    · intro h
      have hb : (e.symm z) 1 = bit := congrFun h 0
      funext j
      have eq : j = atOne := by
        apply Subtype.ext
        rcases Fin.eq_zero_or_eq_succ j.val with he | ⟨i, hi⟩
        · exact (j.property ⟨0, he.symm⟩).elim
        · rw [hi, Fin.eq_zero i]
          rfl
      simpa only [eq, atTarget] using hb
    · intro h
      funext i
      rw [Fin.eq_zero i]
      change (e.symm z) 1 = bit
      rw [atTarget, h]
  change (equatorialDensity φ).val (splitWord 1 1 (e.symm x)).1 (splitWord 1 1 (e.symm y)).1 *
    (Density.basis (fun _ : Fin 1 => bit)).val (splitWord 1 1 (e.symm x)).2 (splitWord 1 1 (e.symm y)).2 =
    (equatorialDensity φ).val x.1 y.1 *
      (Density.basis (fun _ => bit) : Density (OutsideWires (oneWire (0 : Fin 2)))).val x.2 y.2
  simp only [left, LevelledHE.Sanity.P2.Quantum.basis_entry, h₁]

end LevelledHE.Lib.GTransition

end
