module

public import LevelledHE.Lib.GInfra.Density
public import LevelledHE.Defs.G.Procedures

@[expose] public section

namespace LevelledHE.Lib.GInfra

open Cslib.Quantum Matrix
open P2 (Density QWord)
open scoped Kronecker

/-- Keep the data register and split the new reference into the old reference and an independent
register. -/
def referenceLayout (X : Type*) {R S R' : Type*} (e : R' ≃ R × S) :
    X × R' ≃ (X × R) × S :=
  (Equiv.prodCongr (Equiv.refl X) e).trans (Equiv.prodAssoc X R S).symm

/-- Extend the reference by an independent state and arrange it in the given basis order. -/
def extendReference {X R S R' : Type*} [Fintype X] [Fintype R] [Fintype S] [Fintype R']
    (e : R' ≃ R × S) (ρ : Density (X × R)) (σ : Density S) : Density (X × R') :=
  (ρ.tensor σ).reindex (referenceLayout X e)

private theorem onFirst_extend {X R S R' : Type*}
    [Fintype X] [Fintype R] [Fintype S] [Fintype R']
    [DecidableEq X] [DecidableEq R] [DecidableEq S] [DecidableEq R']
    (e : R' ≃ R × S) (U : unitaryGroup X ℂ) :
    (onFirst (κ := R') U) =
      reindexUnitary (referenceLayout X e).symm (onFirst (κ := S) (onFirst (κ := R) U)) := by
  apply Subtype.ext
  ext i j
  rw [onFirst_apply, reindexUnitary_coe, submatrix_apply, onFirst_apply, onFirst_apply]
  have h (v w : R') : v = w ↔ (e v).1 = (e w).1 ∧ (e v).2 = (e w).2 :=
    e.injective.eq_iff.symm.trans Prod.ext_iff
  change U.val i.1 j.1 * (if i.2 = j.2 then 1 else 0) =
    U.val i.1 j.1 * (if (e i.2).1 = (e j.2).1 then 1 else 0) *
      (if (e i.2).2 = (e j.2).2 then 1 else 0)
  simp only [h i.2 j.2]
  split_ifs <;> simp_all

theorem applyUnitary_extend {X R S R' : Type*}
    [Fintype X] [Fintype R] [Fintype S] [Fintype R']
    [DecidableEq X] [DecidableEq R] [DecidableEq S] [DecidableEq R']
    (e : R' ≃ R × S) (U : unitaryGroup X ℂ) (ρ : Density (X × R)) (σ : Density S) :
    (extendReference e ρ σ).applyUnitary (onFirst U) =
      extendReference e (ρ.applyUnitary (onFirst U)) σ := by
  rw [onFirst_extend e U, extendReference, applyUnitary_reindex, applyUnitary_tensor]
  rfl

theorem measure_extend {X A R S R' : Type*}
    [Fintype X] [Fintype R] [Fintype S] [Fintype R']
    [DecidableEq X] [DecidableEq R] [DecidableEq S] [DecidableEq R'] [DecidableEq A]
    (e : R' ≃ R × S) (f : X → A) (ρ : Density (X × R)) (σ : Density S) :
    (extendReference e ρ σ).measure (fun x => f x.1) =
      (ρ.measure (fun x => f x.1)).map (fun (a, post) => (a, extendReference e post σ)) := by
  change ((ρ.tensor σ).reindex (referenceLayout X e)).measure
    ((fun x : (X × R) × S => f x.1.1) ∘ referenceLayout X e) = _
  rw [measure_reindex, measure_tensor ρ σ (fun x : X × R => f x.1), PMF.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem runOp_extend {n : ℕ} {R S R' : Type*}
    [Fintype R] [Fintype S] [Fintype R'] [DecidableEq R] [DecidableEq S] [DecidableEq R']
    (e : R' ≃ R × S) (op : P2.ElementaryOp) (valid : op.WellFormed n)
    (ρ : Density (QWord n × R)) (σ : Density S) :
    P2.QuantumCircuit.runOp op valid (extendReference e ρ σ) =
      (P2.QuantumCircuit.runOp op valid ρ).map (fun (a, post) => (a, extendReference e post σ)) := by
  cases op with
  | gate g =>
    simp only [P2.QuantumCircuit.runOp, applyUnitary_extend, PMF.pure_map]
  | measure i =>
    simp only [P2.QuantumCircuit.runOp]
    rw [measure_extend e (fun x : QWord n => x ⟨i, valid⟩), PMF.map_comp, PMF.map_comp]
    rfl

/-- The fixed-gate circuit preserves an independent register added to its reference. -/
theorem quantumCircuit_run_extend {n : ℕ} {R S R' : Type*}
    [Fintype R] [Fintype S] [Fintype R'] [DecidableEq R] [DecidableEq S] [DecidableEq R']
    (C : P2.QuantumCircuit n) (e : R' ≃ R × S)
    (ρ : Density (QWord n × R)) (σ : Density S) :
    C.run (extendReference e ρ σ) =
      (C.run ρ).map (fun (a, post) => (a, extendReference e post σ)) := by
  unfold P2.QuantumCircuit.run
  let extend := fun ((a, post) : List (Option Bool) × Density (QWord n × R)) =>
    (a, extendReference e post σ)
  rw [show PMF.pure ([], extendReference e ρ σ) = (PMF.pure ([], ρ)).map extend by
    simp only [PMF.pure_map]; rfl]
  generalize List.finRange C.steps.length = steps
  generalize PMF.pure ([], ρ) = law
  induction steps generalizing law with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    rw [PMF.bind_map, PMF.map_bind]
    congr 1
    funext x
    obtain ⟨history, state⟩ := x
    simp only [Function.comp_apply, extend]
    by_cases h : C.steps[i].enabled history = true
    · simp only [h, ite_true]
      rw [runOp_extend, PMF.map_comp, PMF.map_comp]
      rfl
    · simp only [h, Bool.false_eq_true, ite_false, PMF.pure_map]

private theorem implementationInitial_extend {input ancillas : ℕ} {R S R' : Type*}
    [Fintype R] [Fintype S] [Fintype R'] (e : R' ≃ R × S)
    (ρ : Density (QWord input × R)) (σ : Density S) (zero : Density (QWord ancillas)) :
    ((extendReference e ρ σ).tensor zero).reindex
        ((Equiv.prodCongr (P2.splitWord input ancillas) (Equiv.refl R')).trans
          (P2.swapLastRegisters _ _ _)) =
      extendReference e ((ρ.tensor zero).reindex
        ((Equiv.prodCongr (P2.splitWord input ancillas) (Equiv.refl R)).trans
          (P2.swapLastRegisters _ _ _))) σ := by
  apply Subtype.ext
  ext i j
  change (ρ.val (((P2.splitWord input ancillas) i.1).1, (e i.2).1)
          (((P2.splitWord input ancillas) j.1).1, (e j.2).1) * σ.val (e i.2).2 (e j.2).2) *
          zero.val ((P2.splitWord input ancillas) i.1).2 ((P2.splitWord input ancillas) j.1).2 =
      (ρ.val (((P2.splitWord input ancillas) i.1).1, (e i.2).1)
          (((P2.splitWord input ancillas) j.1).1, (e j.2).1) *
        zero.val ((P2.splitWord input ancillas) i.1).2 ((P2.splitWord input ancillas) j.1).2) *
        σ.val (e i.2).2 (e j.2).2
  rw [mul_right_comm]

private theorem implementationDiscard_extend {n retained : ℕ} {R S R' : Type*}
    [Fintype R] [Fintype S] [Fintype R'] (wires : Fin retained ↪ Fin n) (e : R' ≃ R × S)
    (ρ : Density (QWord n × R)) (σ : Density S) :
    ((extendReference e ρ σ).reindex
        ((Equiv.prodCongr (splitEquiv wires) (Equiv.refl R')).trans
          (P2.swapLastRegisters _ _ _)).symm).discardSecond =
      extendReference e ((ρ.reindex
        ((Equiv.prodCongr (splitEquiv wires) (Equiv.refl R)).trans
          (P2.swapLastRegisters _ _ _)).symm).discardSecond) σ := by
  apply Subtype.ext
  ext i j
  change partialTraceRight _ i j = _
  rw [partialTraceRight_apply]
  change (∑ w : P2.OutsideWires wires,
        ρ.val ((splitEquiv wires).symm (i.1, w), (e i.2).1)
          ((splitEquiv wires).symm (j.1, w), (e j.2).1) * σ.val (e i.2).2 (e j.2).2) =
      partialTraceRight _ (i.1, (e i.2).1) (j.1, (e j.2).1) * σ.val (e i.2).2 (e j.2).2
  rw [partialTraceRight_apply, Finset.sum_mul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An implemented call acts identically on its data and preserves an independent extension of
the reference through allocation, execution, and discarding of workspace. -/
theorem runWithRecord_extend {input retained outcomes : ℕ} {R S R' : Type*}
    [Fintype R] [Fintype S] [Fintype R'] [DecidableEq R] [DecidableEq S] [DecidableEq R']
    (I : P2.CircuitImplementation input retained outcomes) (e : R' ≃ R × S)
    (ρ : Density (QWord input × R)) (σ : Density S) :
    I.runWithRecord (extendReference e ρ σ) =
      (I.runWithRecord ρ).map (fun (a, post) => (a, extendReference e post σ)) := by
  simp only [P2.CircuitImplementation.runWithRecord, implementationInitial_extend,
    quantumCircuit_run_extend, PMF.map_comp]
  congr 1
  funext x
  obtain ⟨history, state⟩ := x
  simp only [Function.comp_apply, implementationDiscard_extend]

set_option backward.isDefEq.respectTransparency false in
/-- Every schedule keeps an independent reference extension, including when the circuit is
chosen by a fresh tape. The tape and circuit measurements are preserved. -/
theorem runLocal_extend {b width : ℕ} {R S R' : Type*}
    [Fintype R] [Fintype S] [Fintype R'] [DecidableEq R] [DecidableEq S] [DecidableEq R']
    (s : G.FixedSchedule b width) (ideal : Gate (b + width + width)) (e : R' ≃ R × S)
    (ρ : Density (QWord (b + width + width) × R)) (σ : Density S) :
    s.runLocal ideal (extendReference e ρ σ) =
      (s.runLocal ideal ρ).map (fun (record, post) => (record, extendReference e post σ)) := by
  cases s with
  | exact => simp only [G.FixedSchedule.runLocal, PMF.pure_map, applyUnitary_extend]
  | implemented I =>
    simp only [G.FixedSchedule.runLocal, runWithRecord_extend, PMF.map_comp]
    rfl
  | taped tapeBits select =>
    simp only [G.FixedSchedule.runLocal, PMF.map_bind, runWithRecord_extend, PMF.map_comp]
    rfl

private theorem discardFirst_extend {X R S R' : Type*}
    [Fintype X] [Fintype R] [Fintype S] [Fintype R']
    (e : R' ≃ R × S) (ρ : Density (X × R)) (σ : Density S) :
    (extendReference e ρ σ).discardFirst = (ρ.discardFirst.tensor σ).reindex e := by
  apply Subtype.ext
  ext i j
  change partialTraceLeft _ i j = _
  rw [partialTraceLeft_apply]
  change (∑ x : X, ρ.val (x, (e i).1) (x, (e j).1) * σ.val (e i).2 (e j).2) =
    partialTraceLeft ρ.val (e i).1 (e j).1 * σ.val (e i).2 (e j).2
  rw [partialTraceLeft_apply, Finset.sum_mul]

private theorem tensor_extend {X R S R' : Type*}
    [Fintype X] [Fintype R] [Fintype S] [Fintype R']
    (e : R' ≃ R × S) (ρ : Density X) (τ : Density R) (σ : Density S) :
    ρ.tensor ((τ.tensor σ).reindex e) = extendReference e (ρ.tensor τ) σ := by
  apply Subtype.ext
  ext i j
  exact (mul_assoc (ρ.val i.1 j.1) (τ.val (e i.2).1 (e j.2).1) (σ.val (e i.2).2 (e j.2).2)).symm

set_option backward.isDefEq.respectTransparency false in
/-- An exact primitive preserves an independent extension of the reference. -/
theorem primitiveExact_extend {b n retained outcomes : ℕ} {R S R' : Type*}
    [Fintype R] [Fintype S] [Fintype R'] [DecidableEq R] [DecidableEq S] [DecidableEq R']
    (D : P2.GroupAction b) (code : P2.PrimitiveCode b D.pointBits n retained outcomes)
    (e : R' ≃ R × S) (ρ : Density (QWord n × R)) (σ : Density S) :
    code.exact D rfl (extendReference e ρ σ) =
      (code.exact D rfl ρ).map (fun (bits, post) => (bits, extendReference e post σ)) := by
  cases code with
  | action | fourier =>
    simp only [P2.PrimitiveCode.exact, applyUnitary_extend, PMF.pure_map]
  | rotated bits angle =>
    simp only [P2.PrimitiveCode.exact, P2.rotatedMeasurement, PMF.map_comp, applyUnitary_extend]
    rw [measure_extend e (fun w : QWord 1 => w 0), PMF.map_comp]
    congr 1
    funext x
    obtain ⟨bit, post⟩ := x
    simp only [Function.comp_apply, discardFirst_extend, tensor_extend]

/-- Restoring a primitive's output to its input wires preserves the reference extension. -/
theorem primitiveRestore_extend {b width n retained outcomes : ℕ} {R S R' : Type*}
    [Fintype R] [Fintype S] [Fintype R']
    (code : P2.PrimitiveCode b width n retained outcomes) (e : R' ≃ R × S)
    (ρ : Density (QWord retained × R)) (σ : Density S) :
    code.restore (extendReference e ρ σ) = extendReference e (code.restore ρ) σ := by
  cases code with
  | action | fourier => rfl
  | rotated => simp only [P2.PrimitiveCode.restore, discardFirst_extend, tensor_extend]

/-- Extending the reference preserves and reflects support in a prescribed data subspace. -/
theorem supportedOn_extend_iff {X R S R' : Type*} [Fintype X] [Fintype R] [Fintype S] [Fintype R']
    (e : R' ≃ R × S) (ρ : Density (X × R)) (σ : Density S) (allowed : Set X) :
    (extendReference e ρ σ).SupportedOn {x | x.1 ∈ allowed} ↔
      ρ.SupportedOn {x | x.1 ∈ allowed} := by
  have hentry : ∃ s, σ.val s s ≠ 0 := by
    by_contra! h
    have ht : σ.val.trace = 0 := by simp [Matrix.trace, h]
    rw [σ.property.trace_eq_one] at ht
    exact one_ne_zero ht
  obtain ⟨s, hs⟩ := hentry
  constructor
  · intro h i j hij
    specialize h (i.1, e.symm (i.2, s)) (j.1, e.symm (j.2, s)) hij
    change ρ.val (i.1, (e (e.symm (i.2, s))).1) (j.1, (e (e.symm (j.2, s))).1) *
      σ.val (e (e.symm (i.2, s))).2 (e (e.symm (j.2, s))).2 = 0 at h
    simpa only [Equiv.apply_symm_apply, Prod.eta, mul_eq_zero, hs, or_false] using h
  · intro h i j hij
    have hρ := h (i.1, (e i.2).1) (j.1, (e j.2).1) hij
    change ρ.val (i.1, (e i.2).1) (j.1, (e j.2).1) * σ.val (e i.2).2 (e j.2).2 = 0
    rw [hρ, zero_mul]

end LevelledHE.Lib.GInfra
end
