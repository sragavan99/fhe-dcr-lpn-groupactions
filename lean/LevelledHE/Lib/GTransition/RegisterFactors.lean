module

public import LevelledHE.Lib.GTransition.RegisterSwap
public import LevelledHE.Lib.GTransition.Supports
public import LevelledHE.Lib.GTransition.Fresh

@[expose] public section

namespace LevelledHE.Lib.GTransition

open P2 Cslib.Quantum Matrix
open Sanity.P2.Quantum (basis_entry)
open scoped Kronecker

theorem Density.exists_diag_ne_zero {I : Type*} [Fintype I] (ρ : Density I) :
    ∃ x, ρ.val x x ≠ 0 := by
  by_contra h
  have he : ρ.val.trace = 0 := by
    rw [Matrix.trace]
    exact Finset.sum_eq_zero (fun x _ => not_not.mp (fun hx => h ⟨x, hx⟩))
  exact zero_ne_one (he.symm.trans ρ.property.trace_eq_one)

/-- A register supported at a fixed basis word splits off that word. -/
theorem tensor_basis_of_support_fst {I R : Type*} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]
    (ρ : Density (I × R)) (word : I) (hs : ρ.SupportedOn {x | x.1 = word}) :
    ρ = (Density.basis word).tensor ρ.discardFirst := by
  classical
  apply Subtype.ext
  ext x y
  change ρ.val x y = (Density.basis word).val x.1 y.1 * ρ.discardFirst.val x.2 y.2
  rw [basis_entry]
  by_cases he : x.1 = word ∧ y.1 = word
  · rw [ite_eq_left he, one_mul]
    change ρ.val x y = partialTraceLeft ρ.val x.2 y.2
    rw [partialTraceLeft_apply, Finset.sum_eq_single word]
    · obtain ⟨x, r⟩ := x
      obtain ⟨y, s⟩ := y
      simp only at he
      rw [he.1, he.2]
    · intro z _ hz
      exact hs _ _ (Or.inl hz)
    · simp
  · rw [ite_eq_right he, zero_mul]
    exact hs _ _ (not_and_or.mp he)

/-- A register supported at a fixed basis word splits off that word. -/
theorem tensor_basis_of_support_snd {I R : Type*} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]
    (ρ : Density (I × R)) (word : R) (hs : ρ.SupportedOn {x | x.2 = word}) :
    ρ = ρ.discardSecond.tensor (Density.basis word) := by
  classical
  apply Subtype.ext
  ext x y
  change ρ.val x y = ρ.discardSecond.val x.1 y.1 * (Density.basis word).val x.2 y.2
  rw [basis_entry]
  by_cases he : x.2 = word ∧ y.2 = word
  · rw [ite_eq_left he, mul_one]
    change ρ.val x y = partialTraceRight ρ.val x.1 y.1
    rw [partialTraceRight_apply, Finset.sum_eq_single word]
    · obtain ⟨x, r⟩ := x
      obtain ⟨y, s⟩ := y
      simp only at he
      rw [he.1, he.2]
    · intro z _ hz
      exact hs _ _ (Or.inl hz)
    · simp
  · rw [ite_eq_right he, mul_zero]
    exact hs _ _ (not_and_or.mp he)

/-- A local placement inside another placement preserves the ordering of its density factors. -/
theorem tensorPlacement_trans {k n total : ℕ} (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin total)
    (localState : Density (QWord k)) (localRest : Density (OutsideWires inner))
    (outerRest : Density (OutsideWires outer)) :
    ((((localState.tensor localRest).reindex (splitEquiv inner)).tensor outerRest).reindex (splitEquiv outer)) =
      (localState.tensor ((localRest.tensor outerRest).reindex (GInfra.outsideTransEquiv inner outer))).reindex
        (splitEquiv (inner.trans outer)) := by
  apply Subtype.ext
  ext x y
  have hsplit (w : QWord total) :
      splitEquiv outer w =
        ((splitEquiv inner).symm
            ((splitEquiv (inner.trans outer) w).1,
              (GInfra.outsideTransEquiv inner outer (splitEquiv (inner.trans outer) w).2).1),
          (GInfra.outsideTransEquiv inner outer (splitEquiv (inner.trans outer) w).2).2) := by
    simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using
      GInfra.splitEquiv_trans_symm inner outer (splitEquiv (inner.trans outer) w).1
        (splitEquiv (inner.trans outer) w).2
  simp only [Density.reindex, Density.tensor, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [hsplit x, hsplit y]
  simp only [Equiv.apply_symm_apply]
  exact mul_assoc _ _ _

/-- Extend a factored local state across additional wires supported at a fixed basis word. -/
theorem tensorPlacement_extend_basis {k n total : ℕ} (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin total)
    (localState : Density (QWord k)) (outside : Density (OutsideWires (inner.trans outer)))
    (word : OutsideWires inner)
    (hs : ((localState.tensor outside).reindex (splitEquiv (inner.trans outer))).SupportedOn
      {x | (splitEquiv inner (x ∘ outer)).2 = word}) :
    ∃ rest : Density (OutsideWires outer),
      (localState.tensor outside).reindex (splitEquiv (inner.trans outer)) =
        (((localState.tensor (Density.basis word)).reindex (splitEquiv inner)).tensor rest).reindex
          (splitEquiv outer) := by
  classical
  let e := GInfra.outsideTransEquiv inner outer
  let unpacked := outside.reindex e.symm
  obtain ⟨pivot, hpivot⟩ := Density.exists_diag_ne_zero localState
  have hsupport : unpacked.SupportedOn {x | x.1 = word} := by
    intro x y huv
    let full (u : OutsideWires inner × OutsideWires outer) :=
      (splitEquiv (inner.trans outer)).symm (pivot, e.symm u)
    have hfull (u : OutsideWires inner × OutsideWires outer) :
        (splitEquiv inner (full u ∘ outer)).2 = u.1 := by
      change (splitEquiv inner (splitEquiv outer (full u)).1).2 = u.1
      dsimp only [full]
      rw [GInfra.splitEquiv_trans_symm, show GInfra.outsideTransEquiv inner outer = e from rfl,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hz := hs (full x) (full y)
      (huv.imp (fun h hx => h ((hfull x).symm.trans hx)) (fun h hy => h ((hfull y).symm.trans hy)))
    change localState.val (splitEquiv (inner.trans outer) (full x)).1
      (splitEquiv (inner.trans outer) (full y)).1 *
        outside.val (splitEquiv (inner.trans outer) (full x)).2
          (splitEquiv (inner.trans outer) (full y)).2 = 0 at hz
    simp only [full, Equiv.apply_symm_apply] at hz
    exact (mul_eq_zero.mp hz).resolve_left hpivot
  obtain he := tensor_basis_of_support_fst unpacked word hsupport
  refine ⟨unpacked.discardFirst, ?_⟩
  rw [tensorPlacement_trans, ← he]
  simp only [unpacked, GInfra.density_reindex_trans]
  rw [show GInfra.outsideTransEquiv inner outer = e from rfl, Equiv.self_trans_symm, GInfra.density_reindex_refl]

/-- An independent replacement on a disjoint register preserves fresh wires, even when
the original local factor was not fresh. -/
theorem FreshOn.replace_factor {k m n : ℕ} (first : Fin k ↪ Fin n) (second : Fin m ↪ Fin n)
    (hdisjoint : ∀ i j, first i ≠ second j)
    (localState : Density (QWord k)) (outside : Density (OutsideWires first))
    (hfresh : FreshOn second ((localState.tensor outside).reindex (splitEquiv first)))
    (newState : Density (QWord k)) :
    FreshOn second ((newState.tensor outside).reindex (splitEquiv first)) := by
  obtain ⟨pivot, hpivot⟩ := Density.exists_diag_ne_zero localState
  intro x y h
  let setLocal (w : QWord n) := (splitEquiv first).symm (pivot, (splitEquiv first w).2)
  have hsame (w : QWord n) : setLocal w ∘ second = w ∘ second := by
    funext i
    exact splitEquiv_symm_apply_of_not first pivot (splitEquiv first w).2 (second i)
      (fun ⟨j, hj⟩ => hdisjoint j i hj)
  have hz := hfresh (setLocal x) (setLocal y)
    (h.imp (fun hx h' => hx ((hsame x).symm.trans h')) (fun hy h' => hy ((hsame y).symm.trans h')))
  change localState.val (splitEquiv first (setLocal x)).1 (splitEquiv first (setLocal y)).1 *
    outside.val (splitEquiv first (setLocal x)).2 (splitEquiv first (setLocal y)).2 = 0 at hz
  simp only [setLocal, Equiv.apply_symm_apply] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_left hpivot
  change newState.val (x ∘ first) (y ∘ first) * outside.val (splitEquiv first x).2 (splitEquiv first y).2 = 0
  rw [hzero, mul_zero]

end LevelledHE.Lib.GTransition

end
