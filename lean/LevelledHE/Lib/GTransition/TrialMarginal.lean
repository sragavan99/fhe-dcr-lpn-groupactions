module

public import LevelledHE.Lib.GTransition.ExactMarginal

@[expose] public section

namespace LevelledHE.Lib.GTransition

open P2 Cslib.Quantum Matrix
open GRead (placedMarginal)

abbrev OutsideIndex {n total : ℕ} (wires : Fin n ↪ Fin total) :=
  {j : Fin total // ¬ ∃ i, wires i = j}

noncomputable def outsideWireCount {n total : ℕ} (wires : Fin n ↪ Fin total) : ℕ := by
  classical
  exact Fintype.card (OutsideIndex wires)

noncomputable def outsideWireIndex {n total : ℕ} (wires : Fin n ↪ Fin total) :
    Fin (outsideWireCount wires) ≃ OutsideIndex wires := by
  classical
  exact (Fintype.equivFin _).symm

/-- Keep the selected trial wires and all wires outside the trial block. -/
noncomputable def keepWithOutside {k n total : ℕ} (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin total) :
    Fin (k + outsideWireCount outer) ↪ Fin total :=
  ⟨Fin.addCases (fun i => outer (inner i)) (fun i => (outsideWireIndex outer i).val), by
    intro i j h
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left] at h
        exact congrArg (Fin.castAdd _) (inner.injective (outer.injective h))
      | right j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact ((outsideWireIndex outer j).property ⟨inner i, h⟩).elim
    | right i =>
      cases j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact ((outsideWireIndex outer i).property ⟨inner j, h.symm⟩).elim
      | right j =>
        simp only [Fin.addCases_right] at h
        exact congrArg (Fin.natAdd _) ((outsideWireIndex outer).injective (Subtype.ext h))⟩

theorem keepWithOutside_left {k n total : ℕ} (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin total)
    (i : Fin k) : keepWithOutside inner outer (Fin.castAdd _ i) = outer (inner i) := by
  simp only [keepWithOutside, Function.Embedding.coeFn_mk, Fin.addCases_left]

theorem keepWithOutside_right {k n total : ℕ} (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin total)
    (i : Fin (outsideWireCount outer)) : keepWithOutside inner outer (Fin.natAdd k i) = (outsideWireIndex outer i).val := by
  simp only [keepWithOutside, Function.Embedding.coeFn_mk, Fin.addCases_right]

/-- Split the retained register into the local wires and the whole outside reference. -/
noncomputable def keepWithOutsideSplit {k n total : ℕ} (outer : Fin n ↪ Fin total) :
    QWord (k + outsideWireCount outer) ≃ QWord k × OutsideWires outer :=
  (splitWord _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (outsideWireIndex outer) (Equiv.refl Bool)))

private noncomputable def discardIndex {k n total : ℕ} (inner : Fin k ↪ Fin n)
    (outer : Fin n ↪ Fin total) (i : OutsideIndex inner) : OutsideIndex (keepWithOutside inner outer) :=
  ⟨outer i.val, by
    rintro ⟨j, hj⟩
    cases j using Fin.addCases with
    | left j => exact i.property ⟨j, outer.injective ((keepWithOutside_left inner outer j).symm.trans hj)⟩
    | right j =>
      exact (outsideWireIndex outer j).property ⟨i.val, hj.symm.trans (keepWithOutside_right inner outer j)⟩⟩

private theorem discardIndex_bijective {k n total : ℕ} (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin total) :
    Function.Bijective (discardIndex inner outer) := by
  classical
  constructor
  · intro i j h
    exact Subtype.ext (outer.injective (congrArg Subtype.val h))
  · intro j
    by_cases h : ∃ i, outer i = j.val
    · obtain ⟨i, hi⟩ := h
      refine ⟨⟨i, ?_⟩, Subtype.ext hi⟩
      rintro ⟨l, hl⟩
      exact j.property ⟨Fin.castAdd _ l, (keepWithOutside_left inner outer l).trans
        ((congrArg outer hl).trans hi)⟩
    · exact (j.property ⟨Fin.natAdd k ((outsideWireIndex outer).symm ⟨j.val, h⟩),
        (keepWithOutside_right inner outer _).trans
          (congrArg Subtype.val ((outsideWireIndex outer).apply_symm_apply ⟨j.val, h⟩))⟩).elim

private noncomputable def discardEquiv {k n total : ℕ} (inner : Fin k ↪ Fin n)
    (outer : Fin n ↪ Fin total) : OutsideWires (keepWithOutside inner outer) ≃ OutsideWires inner :=
  Equiv.arrowCongr (Equiv.ofBijective _ (discardIndex_bijective inner outer)).symm (Equiv.refl Bool)

private theorem split_keepWithOutside {k n total : ℕ} (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin total)
    (x : QWord (k + outsideWireCount outer)) (r : OutsideWires (keepWithOutside inner outer)) :
    splitEquiv outer ((splitEquiv (keepWithOutside inner outer)).symm (x, r)) =
      ((splitEquiv inner).symm ((keepWithOutsideSplit outer x).1, discardEquiv inner outer r),
        (keepWithOutsideSplit outer x).2) := by
  apply Prod.ext
  · apply (splitEquiv inner).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext i
      change (splitEquiv (keepWithOutside inner outer)).symm (x, r) (outer (inner i)) =
        x (Fin.castAdd _ i)
      rw [← keepWithOutside_left inner outer i]
      exact splitEquiv_symm_apply_wire _ _ _ _
    · funext i
      change (splitEquiv (keepWithOutside inner outer)).symm (x, r) (outer i.val) =
        r (discardIndex inner outer i)
      exact splitEquiv_symm_apply_of_not _ _ _ _ (discardIndex inner outer i).property
  · funext i
    change (splitEquiv (keepWithOutside inner outer)).symm (x, r) i.val =
      x (Fin.natAdd k ((outsideWireIndex outer).symm i))
    rw [← show keepWithOutside inner outer (Fin.natAdd k ((outsideWireIndex outer).symm i)) = i.val by
      rw [keepWithOutside_right, Equiv.apply_symm_apply]]
    exact splitEquiv_symm_apply_wire _ _ _ _

/-- Discarding unused trial wires keeps the trial's local marginal in tensor product
with the original independent outside register. -/
theorem placedMarginal_keepWithOutside {k n total : ℕ}
    (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin total)
    (localState : Density (QWord n)) (outside : Density (OutsideWires outer)) :
    placedMarginal (keepWithOutside inner outer) ((localState.tensor outside).reindex (splitEquiv outer)) =
      ((placedMarginal inner localState).tensor outside).reindex (keepWithOutsideSplit outer) := by
  classical
  apply Subtype.ext
  ext x y
  -- Write the partial traces as sums indexed by the unused words.
  simp only [placedMarginal, Density.discardSecond, Density.reindex, Density.tensor,
    partialTraceRight_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  refine Fintype.sum_equiv (discardEquiv inner outer) _ _ fun r => ?_
  rw [split_keepWithOutside, split_keepWithOutside]

end LevelledHE.Lib.GTransition

end
