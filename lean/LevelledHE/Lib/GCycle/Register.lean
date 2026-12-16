module

public import LevelledHE.Lib.GCycle.Sampler

@[expose] public section

namespace LevelledHE.Lib.GCycle

open P2 Cslib.Quantum Matrix
open LevelledHE.Sanity.P2.Quantum (basis_entry)
open scoped Kronecker

abbrev OffWires {I J : Type} (a : I ↪ J) := {j : J // ¬ ∃ i, a i = j}

noncomputable def adviceSplit {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (a : I ↪ J) :
    (J → Bool) ≃ (I → Bool) × (OffWires a → Bool) := by
  classical
  exact (Equiv.piEquivPiSubtypeProd (fun j => ∃ i, a i = j) fun _ => Bool).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective a a.injective).symm (Equiv.refl _))
      (Equiv.refl _))

/-- Mixed advice on its selected wires, in product with a fixed word on all other wires. -/
noncomputable def advisedDensity {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (a : I ↪ J)
    (advice : Density (I → Bool)) (word : J → Bool) : Density (J → Bool) := by
  classical
  exact (advice.tensor (Density.basis (fun j : OffWires a => word j.val))).reindex (adviceSplit a)

theorem advisedDensity_entry {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (a : I ↪ J)
    (advice : Density (I → Bool)) (word x y : J → Bool) [Decidable (∀ j : OffWires a,
      x j.val = word j.val ∧ y j.val = word j.val)] :
    (advisedDensity a advice word).val x y =
      if (∀ j : OffWires a, x j.val = word j.val ∧ y j.val = word j.val) then
        advice.val (x ∘ a) (y ∘ a) else 0 := by
  classical
  change advice.val (x ∘ a) (y ∘ a) *
    (Density.basis (fun j : OffWires a => word j.val)).val (fun j => x j.val) (fun j => y j.val) = _
  rw [basis_entry]
  have h : ((fun j : OffWires a => x j.val) = (fun j => word j.val) ∧
        (fun j : OffWires a => y j.val) = (fun j => word j.val)) ↔
        ∀ j : OffWires a, x j.val = word j.val ∧ y j.val = word j.val := by
    simp only [funext_iff, forall_and]
  simp only [h]
  split_ifs <;> simp

private theorem density_tensor_unit_entry {I : Type} [Fintype I] (ρ : Density I)
    (x y : I × Unit) :
    (ρ.tensor (Density.basis ())).val x y = ρ.val x.1 y.1 := by
  change ρ.val x.1 y.1 * (Density.basis ()).val x.2 y.2 = _
  simp [basis_entry, Subsingleton.elim x.2 (), Subsingleton.elim y.2 ()]

private theorem liftDensity_entry {n m : ℕ} (wires : Fin n ↪ Fin m)
    (ρ : Density (QWord n × Unit)) (outside : Density (OutsideWires wires))
    (x y : QWord m × Unit) :
    (liftDensity wires ρ outside).val x y =
      ρ.val (x.1 ∘ wires, x.2) (y.1 ∘ wires, y.2) *
        outside.val (fun j => x.1 j.val) (fun j => y.1 j.val) := rfl

def offWireEmbedding {I J : Type} (wires : I ↪ J) : OffWires wires ↪ J :=
  ⟨Subtype.val, Subtype.val_injective⟩

theorem advisedDensity_word_congr {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (a : I ↪ J)
    (advice : Density (I → Bool)) {x y : J → Bool}
    (h : ∀ j : OffWires a, x j.val = y j.val) :
    advisedDensity a advice x = advisedDensity a advice y := by
  have heq : (fun j : OffWires a => x j.val) = (fun j : OffWires a => y j.val) := funext h
  simp only [advisedDensity, heq]

private theorem basis_pair_entry {n : ℕ} (w : QWord n) (x y : QWord n × Unit) :
    (Density.basis (w, ())).val x y = if x.1 = w ∧ y.1 = w then 1 else 0 := by
  obtain ⟨x, ⟨⟩⟩ := x
  obtain ⟨y, ⟨⟩⟩ := y
  simp [basis_entry]

/-- A placed basis register and outside advice give the prescribed global product state. -/
theorem liftDensity_basis_advised {n m d : ℕ} (wires : Fin n ↪ Fin m)
    (a : Fin d ↪ OffWires wires) (advice : Density (QWord d)) (x : QWord n) (outside : QWord m) :
    liftDensity wires (Density.basis (x, ()))
        (advisedDensity a advice (fun j : OffWires wires => outside j.val)) =
      (advisedDensity (a.trans (offWireEmbedding wires)) advice (glue wires x outside)).tensor
        (Density.basis ()) := by
  classical
  apply Subtype.ext
  ext u v
  rw [liftDensity_entry, basis_pair_entry, density_tensor_unit_entry, advisedDensity_entry,
    advisedDensity_entry]
  have conditions :
      ((u.1 ∘ wires = x ∧ v.1 ∘ wires = x) ∧
        ∀ j : OffWires a, u.1 j.val.val = outside j.val.val ∧ v.1 j.val.val = outside j.val.val) ↔
      ∀ j : OffWires (a.trans (offWireEmbedding wires)),
        u.1 j.val = glue wires x outside j.val ∧ v.1 j.val = glue wires x outside j.val := by
    constructor
    · rintro ⟨⟨hu, hv⟩, hout⟩ j
      by_cases hj : ∃ i, wires i = j.val
      · obtain ⟨i, hi⟩ := hj
        rw [← hi, glue_apply_emb]
        exact ⟨congrFun hu i, congrFun hv i⟩
      · have hj' (i : Fin d) : a i ≠ ⟨j.val, hj⟩ := fun h =>
          j.property ⟨i, congrArg Subtype.val h⟩
        rw [glue_of_not _ _ _ (forall_not_of_not_exists hj)]
        exact hout ⟨⟨j.val, hj⟩, not_exists.mpr hj'⟩
    · intro h
      constructor
      · have hon (i : Fin n) : ¬ ∃ k, (a.trans (offWireEmbedding wires)) k = wires i := by
          rintro ⟨k, hk⟩
          exact (a k).property ⟨i, hk.symm⟩
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · simpa only [Function.comp_apply, glue_apply_emb] using (h ⟨wires i, hon i⟩).1
        · simpa only [Function.comp_apply, glue_apply_emb] using (h ⟨wires i, hon i⟩).2
      · intro j
        have hj : ¬ ∃ k, (a.trans (offWireEmbedding wires)) k = j.val.val := by
          rintro ⟨k, hk⟩
          exact j.property ⟨k, Subtype.ext hk⟩
        simpa only [glue_of_not _ _ _ (forall_not_of_not_exists j.val.property)] using
          h ⟨j.val.val, hj⟩
  simp only [← conditions]
  split_ifs <;> simp_all
  rfl

/-- A placed advised register and an outside basis word give the same global product state. -/
theorem liftDensity_advised_basis {n m d : ℕ} (wires : Fin n ↪ Fin m)
    (a : Fin d ↪ Fin n) (advice : Density (QWord d)) (word : QWord m) :
    liftDensity wires ((advisedDensity a advice (word ∘ wires)).tensor (Density.basis ()))
        (Density.basis (fun j : OffWires wires => word j.val)) =
      (advisedDensity (a.trans wires) advice word).tensor (Density.basis ()) := by
  classical
  apply Subtype.ext
  ext u v
  rw [liftDensity_entry, density_tensor_unit_entry, density_tensor_unit_entry, advisedDensity_entry,
    basis_entry, advisedDensity_entry]
  have conditions :
      ((∀ j : OffWires a, u.1 (wires j.val) = word (wires j.val) ∧
          v.1 (wires j.val) = word (wires j.val)) ∧
        ((fun j : OffWires wires => u.1 j.val) = (fun j => word j.val) ∧
          (fun j : OffWires wires => v.1 j.val) = (fun j => word j.val))) ↔
      ∀ j : OffWires (a.trans wires), u.1 j.val = word j.val ∧ v.1 j.val = word j.val := by
    constructor
    · rintro ⟨hin, hu, hv⟩ j
      by_cases hj : ∃ i, wires i = j.val
      · obtain ⟨i, hi⟩ := hj
        have ha : ¬ ∃ k, a k = i := by
          rintro ⟨k, rfl⟩
          exact j.property ⟨k, hi⟩
        rw [← hi]
        exact hin ⟨i, ha⟩
      · exact ⟨congrFun hu ⟨j.val, hj⟩, congrFun hv ⟨j.val, hj⟩⟩
    · intro h
      constructor
      · intro j
        exact h ⟨wires j.val, fun ⟨k, hk⟩ => j.property ⟨k, wires.injective hk⟩⟩
      · have hout (j : OffWires wires) : ¬ ∃ i, (a.trans wires) i = j.val :=
          fun ⟨i, hi⟩ => j.property ⟨a i, hi⟩
        exact ⟨funext fun j => (h ⟨j.val, hout j⟩).1, funext fun j => (h ⟨j.val, hout j⟩).2⟩
  simp only [← conditions, Function.comp_apply]
  split_ifs <;> simp_all
  rfl

def testAdviceWires (A : QuantumTest) : Fin A.adviceQubits ↪ Fin A.qubits :=
  ⟨fun i => ⟨A.inputQubits + i.val, by
      have := i.isLt
      unfold QuantumTest.qubits
      omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

theorem testAdviceWires_val (A : QuantumTest) (i : Fin A.adviceQubits) :
    (testAdviceWires A i).val = A.inputQubits + i.val := rfl

def testClassicalWord (A : QuantumTest) (word : List Bool) : QWord A.qubits :=
  fun i => if i.val < A.inputQubits then word[i.val]?.getD false else false

private theorem off_testAdviceWires (A : QuantumTest) (j : OffWires (testAdviceWires A)) :
    j.val.val < A.inputQubits ∨ A.inputQubits + A.adviceQubits ≤ j.val.val := by
  by_contra! h
  refine j.property ⟨⟨j.val.val - A.inputQubits, by omega⟩, Fin.ext ?_⟩
  simp only [testAdviceWires_val]
  omega

theorem initialState_advisedDensity (A : QuantumTest) (word : List Bool) :
    A.initialState word = advisedDensity (testAdviceWires A) A.advice (testClassicalWord A word) := by
  classical
  apply Subtype.ext
  ext x y
  erw [advisedDensity_entry]
  let input (x : QWord A.qubits) (i : Fin A.inputQubits) :=
    x ⟨i.val, by have := i.isLt; unfold QuantumTest.qubits; omega⟩
  let work (x : QWord A.qubits) (i : Fin A.workQubits) :=
    x ⟨A.inputQubits + A.adviceQubits + i.val,
      by have := i.isLt; unfold QuantumTest.qubits; omega⟩
  let b : QWord A.inputQubits := fun i => word[i.val]?.getD false
  let z : QWord A.workQubits := fun _ => false
  simp only [QuantumTest.initialState, Density.reindex, Density.tensor, submatrix_apply, kroneckerMap_apply]
  change ((Density.basis b).val (input x) (input y) *
      A.advice.val (x ∘ testAdviceWires A) (y ∘ testAdviceWires A)) *
    (Density.basis z).val (work x) (work y) = _
  rw [basis_entry, basis_entry]
  have conditions :
      ((input x = b ∧ input y = b) ∧ (work x = z ∧ work y = z)) ↔
      ∀ j : OffWires (testAdviceWires A),
        x j.val = testClassicalWord A word j.val ∧ y j.val = testClassicalWord A word j.val := by
    constructor
    · rintro ⟨⟨hx, hy⟩, ⟨hxu, hyu⟩⟩ j
      obtain hj | hj := off_testAdviceWires A j
      · simpa only [input, b, testClassicalWord, ite_eq_left hj] using
          And.intro (congrFun hx ⟨j.val.val, hj⟩) (congrFun hy ⟨j.val.val, hj⟩)
      · have hj' : ¬ j.val.val < A.inputQubits := by omega
        let i : Fin A.workQubits := ⟨j.val.val - (A.inputQubits + A.adviceQubits), by
          have := j.val.isLt
          unfold QuantumTest.qubits at this
          omega⟩
        have hi : ⟨A.inputQubits + A.adviceQubits + i.val, by
              have := i.isLt
              unfold QuantumTest.qubits
              omega⟩ = j.val := Fin.ext (by simp only [i]; omega)
        simpa only [work, z, hi, testClassicalWord, ite_eq_right hj'] using
          And.intro (congrFun hxu i) (congrFun hyu i)
    · intro h
      have hin (i : Fin A.inputQubits) :
          ¬ ∃ k, testAdviceWires A k = ⟨i.val, by have := i.isLt; unfold QuantumTest.qubits; omega⟩ := by
        rintro ⟨k, hk⟩
        have hv := congrArg Fin.val hk
        simp only [testAdviceWires_val] at hv
        omega
      have hout (i : Fin A.workQubits) :
          ¬ ∃ k, testAdviceWires A k = ⟨A.inputQubits + A.adviceQubits + i.val,
            by have := i.isLt; unfold QuantumTest.qubits; omega⟩ := by
        rintro ⟨k, hk⟩
        have hv := congrArg Fin.val hk
        simp only [testAdviceWires_val] at hv
        have := k.isLt
        omega
      have hin' (i : Fin A.inputQubits) :
          input x i = b i ∧ input y i = b i := by
        simpa only [input, b, testClassicalWord, ite_eq_left i.isLt] using h ⟨_, hin i⟩
      have hout' (i : Fin A.workQubits) : work x i = z i ∧ work y i = z i := by
        have hle : ¬ A.inputQubits + A.adviceQubits + i.val < A.inputQubits := by omega
        simpa only [work, z, testClassicalWord, ite_eq_right hle] using h ⟨_, hout i⟩
      exact ⟨⟨funext fun i => (hin' i).1, funext fun i => (hin' i).2⟩,
        ⟨funext fun i => (hout' i).1, funext fun i => (hout' i).2⟩⟩
  simp only [← conditions]
  split_ifs <;> simp_all
  rfl

end LevelledHE.Lib.GCycle

end
