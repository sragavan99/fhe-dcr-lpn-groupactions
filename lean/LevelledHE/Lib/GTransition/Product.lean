module

public import LevelledHE.Lib.GTransition.Fusion
public import LevelledHE.Lib.GInfra.Density

@[expose] public section

namespace LevelledHE.Lib.GTransition

open Cslib.Quantum P2 Matrix
open scoped BigOperators Kronecker

/-- A one-qubit matrix entry indexed by the two values at that wire. -/
def qubitEntry (ρ : Density (QWord 1)) (x y : Bool) : ℂ :=
  ρ.val (fun _ => x) (fun _ => y)

/-- The selected wires are independent single-qubit factors beside the outside density. -/
def HasQubitFactors {k n : ℕ} (wires : Fin k ↪ Fin n) (factor : Fin k → Density (QWord 1))
    (outside : Density (OutsideWires wires)) (ρ : Density (QWord n)) : Prop :=
  ∀ x y, ρ.val x y = (∏ i, qubitEntry (factor i) (x (wires i)) (y (wires i))) *
    outside.val (fun j => x j.val) (fun j => y j.val)

theorem qubitEntry_apply (ρ : Density (QWord 1)) (x y : QWord 1) :
    ρ.val x y = qubitEntry ρ (x 0) (y 0) := by
  have const (u : QWord 1) : (fun _ : Fin 1 => u 0) = u := by
    funext i
    rw [Fin.eq_zero i]
  rw [qubitEntry, const x, const y]

/-- If the matrix entries split, the outside part is the normalized marginal on those wires. -/
private theorem tensor_split_of_entries {k n : ℕ} (wires : Fin k ↪ Fin n)
    (ρ : Density (QWord n)) (localState : Density (QWord k))
    (rest : Matrix (OutsideWires wires) (OutsideWires wires) ℂ)
    (entries : ∀ x y, ρ.val x y = localState.val (x ∘ wires) (y ∘ wires) *
      rest (fun j => x j.val) (fun j => y j.val)) :
    ∃ outside : Density (OutsideWires wires), outside.val = rest ∧
      ρ = (localState.tensor outside).reindex (splitEquiv wires) := by
  classical
  let outside := (ρ.reindex (splitEquiv wires).symm).discardFirst
  have split (x y : QWord k × OutsideWires wires) :
      ρ.val ((splitEquiv wires).symm x) ((splitEquiv wires).symm y) =
        localState.val x.1 y.1 * rest x.2 y.2 := by
    rw [entries]
    have fst (p : QWord k × OutsideWires wires) : (splitEquiv wires).symm p ∘ wires = p.1 :=
      congrArg Prod.fst ((splitEquiv wires).apply_symm_apply p)
    have snd (p : QWord k × OutsideWires wires) : (fun j : {j // ¬∃ i, wires i = j} =>
        (splitEquiv wires).symm p j.val) = p.2 :=
      congrArg Prod.snd ((splitEquiv wires).apply_symm_apply p)
    rw [fst x, fst y, snd x, snd y]
  have hRest : outside.val = rest := by
    ext u v
    change partialTraceLeft ((ρ.val).submatrix (splitEquiv wires).symm (splitEquiv wires).symm) u v = _
    rw [partialTraceLeft_apply]
    simp only [submatrix_apply, split, ← Finset.sum_mul]
    change localState.val.trace * rest u v = rest u v
    rw [localState.property.trace_eq_one, one_mul]
  refine ⟨outside, hRest, ?_⟩
  apply Subtype.ext
  ext x y
  change ρ.val x y = localState.val (x ∘ wires) (y ∘ wires) *
    outside.val (fun j => x j.val) (fun j => y j.val)
  rw [hRest, entries]

/-- The product invariant may be split at any ordered selection of local qubits and restored
with new factors on those wires, retaining the same density on all other wires. -/
theorem split_qubitFactors {m k n : ℕ} (wires : Fin m ↪ Fin n) (select : Fin k ↪ Fin m)
    (factor : Fin m → Density (QWord 1)) (outside : Density (OutsideWires wires))
    (ρ : Density (QWord n)) (hρ : HasQubitFactors wires factor outside ρ)
    (localState : Density (QWord k))
    (hl : ∀ x y, localState.val x y = ∏ i, qubitEntry (factor (select i)) (x i) (y i)) :
    ∃ rest : Density (OutsideWires (select.trans wires)),
      ρ = (localState.tensor rest).reindex (splitEquiv (select.trans wires)) ∧
      ∀ (factor' : Fin m → Density (QWord 1)) (localState' : Density (QWord k)),
        (∀ i, (¬∃ j, select j = i) → factor' i = factor i) →
        (∀ x y, localState'.val x y = ∏ i, qubitEntry (factor' (select i)) (x i) (y i)) →
        HasQubitFactors wires factor' outside
          ((localState'.tensor rest).reindex (splitEquiv (select.trans wires))) := by
  classical
  let selected := (Finset.univ : Finset (Fin k)).map select
  let others := (Finset.univ : Finset (Fin m)) \ selected
  let localWires := select.trans wires
  have hnot (i : Fin m) : i ∈ others → ¬∃ j, select j = i := by
    intro hi
    simpa only [selected, others, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_map] using hi
  let pick (i : others) :=
    (⟨wires i.val, fun ⟨j, hj⟩ => hnot i.val i.property ⟨j, wires.injective hj⟩⟩ :
      {j : Fin n // ¬∃ i, localWires i = j})
  let restrictOutside (x : OutsideWires localWires) : OutsideWires wires :=
    fun j => x ⟨j.val, fun ⟨i, hi⟩ => j.property ⟨select i, hi⟩⟩
  let restMatrix : Matrix (OutsideWires localWires) (OutsideWires localWires) ℂ :=
    fun x y => (∏ i ∈ others.attach, qubitEntry (factor i.val) (x (pick i)) (y (pick i))) *
      outside.val (restrictOutside x) (restrictOutside y)
  have hsplit (f : Fin m → Density (QWord 1)) (x y : QWord n) :
      (∏ i, qubitEntry (f i) (x (wires i)) (y (wires i))) =
        (∏ i, qubitEntry (f (select i)) (x (localWires i)) (y (localWires i))) *
          (∏ i ∈ others.attach, qubitEntry (f i.val) (x (wires i.val)) (y (wires i.val))) := by
    let g : Fin m → ℂ := fun i => qubitEntry (f i) (x (wires i)) (y (wires i))
    change (∏ i, g i) = (∏ i, g (select i)) * ∏ i ∈ others.attach, g i.val
    rw [Finset.prod_attach others g, ← Finset.prod_map Finset.univ select g, mul_comm]
    exact (Finset.prod_sdiff (Finset.subset_univ selected)).symm
  obtain ⟨rest, hrest, hρ'⟩ := tensor_split_of_entries localWires ρ localState restMatrix (by
    intro x y
    rw [hρ, hl, hsplit]
    change _ = _ * (_ * _)
    exact mul_assoc _ _ _)
  refine ⟨rest, hρ', ?_⟩
  intro factor' localState' hsame hlocal x y
  change localState'.val (x ∘ localWires) (y ∘ localWires) *
    rest.val (fun j => x j.val) (fun j => y j.val) = _
  rw [hrest, hlocal, hsplit]
  have hothers : (∏ i ∈ others.attach, qubitEntry (factor' i.val) (x (wires i.val)) (y (wires i.val))) =
      ∏ i ∈ others.attach, qubitEntry (factor i.val) (x (wires i.val)) (y (wires i.val)) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [hsame i.val (hnot i.val i.property)]
  rw [hothers]
  exact (mul_assoc _ _ _).symm

/-- The selected factor is in tensor product with the rest of the state. -/
theorem wireHasPhase_of_factor {m n : ℕ} (wires : Fin m ↪ Fin n)
    (factor : Fin m → Density (QWord 1)) (outside : Density (OutsideWires wires))
    (ρ : Density (QWord n)) (hρ : HasQubitFactors wires factor outside ρ)
    (i : Fin m) (φ : ℝ) (hφ : factor i = equatorialDensity φ) : WireHasPhase (wires i) φ ρ := by
  classical
  obtain ⟨rest, hr, -⟩ := split_qubitFactors wires (oneWire i) factor outside ρ hρ (factor i) (by
    intro x y
    rw [Fin.prod_univ_one]
    exact qubitEntry_apply (factor i) x y)
  refine ⟨rest, ?_⟩
  change ρ.reindex (splitEquiv ((oneWire i).trans wires)).symm = (equatorialDensity φ).tensor rest
  rw [hr, GInfra.density_reindex_trans, Equiv.symm_trans_self, GInfra.density_reindex_refl, hφ]

end LevelledHE.Lib.GTransition

end
