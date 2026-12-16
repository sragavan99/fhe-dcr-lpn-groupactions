module

public import LevelledHE.Lib.Syndrome.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Finite-field linear symmetries of full-rank matrices. -/

@[expose] public section

namespace LevelledHE.Lib.Syndrome

open scoped Matrix
open Module

private theorem sum_extend_inl {r : ℕ} [Fact r.Prime] {ι V : Type*}
    [AddCommGroup V] [Module (ZMod r) V]
    {v : ι → V} (hv : LinearIndependent (ZMod r) v) (i : ι) :
    Basis.sumExtend hv (Sum.inl i) = v i := by
  rw [Basis.sumExtend, Basis.reindex_apply]
  change (Basis.extend hv.linearIndepOn_id) (_ : hv.linearIndepOn_id.extend _) = v i
  rw [Basis.extend_apply_self]
  rfl

theorem exists_linear_equiv_apply_of_independent {r : ℕ} [Fact r.Prime] {ι V : Type*}
    [Fintype ι] [AddCommGroup V] [Module (ZMod r) V] [Finite V]
    {v w : ι → V} (hv : LinearIndependent (ZMod r) v)
    (hw : LinearIndependent (ZMod r) w) :
    ∃ e : V ≃ₗ[ZMod r] V, ∀ i, e (v i) = w i := by
  classical
  let _ := Fintype.ofFinite (Basis.sumExtendIndex hv)
  let _ := Fintype.ofFinite (Basis.sumExtendIndex hw)
  have hc := (Module.finrank_eq_card_basis (Basis.sumExtend hv)).symm.trans
    (Module.finrank_eq_card_basis (Basis.sumExtend hw))
  simp only [Fintype.card_sum, Nat.add_left_cancel_iff] at hc
  let u := Fintype.equivOfCardEq hc
  let e := (Basis.sumExtend hv).equiv (Basis.sumExtend hw) (Equiv.sumCongr (Equiv.refl ι) u)
  refine ⟨e, fun i => ?_⟩
  rw [← sum_extend_inl hv i, ← sum_extend_inl hw i]
  exact Basis.equiv_apply _ _ _ _

theorem exists_mul_eq_of_rank_eq_height {r a b : ℕ} [Fact r.Prime]
    (G H : Matrix (Fin a) (Fin b) (ZMod r)) (hG : G.rank = a) (hH : H.rank = a) :
    ∃ U V : Matrix (Fin b) (Fin b) (ZMod r), U * V = 1 ∧ V * U = 1 ∧ G * U = H := by
  obtain ⟨e, he⟩ := exists_linear_equiv_apply_of_independent
    ((row_independent_iff_rank G).mpr hG) ((row_independent_iff_rank H).mpr hH)
  let U := e.toLinearMap.toMatrix'ᵀ
  let V := e.symm.toLinearMap.toMatrix'ᵀ
  have h₁ : U * V = 1 := by
    change e.toLinearMap.toMatrix'ᵀ * e.symm.toLinearMap.toMatrix'ᵀ = 1
    rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_mul]
    have hl : e.symm.toLinearMap * e.toLinearMap = 1 :=
      LinearMap.ext e.symm_apply_apply
    rw [hl, LinearMap.toMatrix'_one, Matrix.transpose_one]
  have h₂ : V * U = 1 := by
    change e.symm.toLinearMap.toMatrix'ᵀ * e.toLinearMap.toMatrix'ᵀ = 1
    rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_mul]
    have hl : e.toLinearMap * e.symm.toLinearMap = 1 :=
      LinearMap.ext e.apply_symm_apply
    rw [hl, LinearMap.toMatrix'_one, Matrix.transpose_one]
  refine ⟨U, V, h₁, h₂, Matrix.ext fun i j => ?_⟩
  have hi := congrFun (he i) j
  change e.toLinearMap (G.row i) j = H i j at hi
  rw [← LinearMap.toMatrix'_mulVec, ← Matrix.vecMul_transpose] at hi
  exact hi

theorem rank_mul_eq_of_mul_eq_one_left {r a b : ℕ} [Fact r.Prime]
    (A : Matrix (Fin a) (Fin b) (ZMod r)) {U V : Matrix (Fin a) (Fin a) (ZMod r)}
    (h : V * U = 1) : (U * A).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
  simpa [← Matrix.mul_assoc, h] using Matrix.rank_mul_le_right V (U * A)

theorem rank_mul_eq_of_mul_eq_one_right {r a b : ℕ} [Fact r.Prime]
    (A : Matrix (Fin a) (Fin b) (ZMod r)) {U V : Matrix (Fin b) (Fin b) (ZMod r)}
    (h : U * V = 1) : (A * U).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left _ _) ?_
  simpa [Matrix.mul_assoc, h] using Matrix.rank_mul_le_left (A * U) V

end LevelledHE.Lib.Syndrome

end
