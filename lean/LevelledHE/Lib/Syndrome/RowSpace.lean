module

public import LevelledHE.Lib.Syndrome.Symmetry
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Incidence bounds for the row space of a uniform full-row-rank matrix. -/

@[expose] public section

namespace LevelledHE.Lib.Syndrome

open scoped BigOperators Matrix

variable {r a b d : ℕ} [Fact r.Prime]

noncomputable def fullRowRankSet (r a b : ℕ) [Fact r.Prime] :
    Finset (Matrix (Fin a) (Fin b) (ZMod r)) := by
  classical
  exact Finset.univ.filter (fun M => M.rank = a)

@[simp] theorem mem_fullRowRankSet (M : Matrix (Fin a) (Fin b) (ZMod r)) :
    M ∈ fullRowRankSet r a b ↔ M.rank = a := by simp [fullRowRankSet]

theorem fullRowRankSet_nonempty (h : a ≤ b) : (fullRowRankSet r a b).Nonempty := by
  obtain ⟨M, hM⟩ := exists_rank_eq_height (r := r) h
  exact ⟨M, (mem_fullRowRankSet M).mpr hM⟩

private noncomputable def rowSpace (M : Matrix (Fin a) (Fin b) (ZMod r)) :
    Submodule (ZMod r) (Fin b → ZMod r) := Submodule.span (ZMod r) (Set.range M.row)

private theorem range_mulVec_transpose_eq_rowSpace (M : Matrix (Fin a) (Fin b) (ZMod r)) :
    Set.range Mᵀ.mulVec = ↑(rowSpace M) := by
  rw [← Matrix.coe_mulVecLin, ← LinearMap.coe_range, Matrix.range_mulVecLin, Matrix.col_transpose]
  rfl

private theorem mulVec_transpose_injective (M : Matrix (Fin a) (Fin b) (ZMod r))
    (hM : M.rank = a) : Function.Injective Mᵀ.mulVec := by
  apply Matrix.mulVec_injective_iff.mpr
  rw [Matrix.col_transpose]
  exact (row_independent_iff_rank M).mpr hM

theorem mul_transpose_injective_of_rank_eq_height (M : Matrix (Fin a) (Fin b) (ZMod r))
    (hM : M.rank = a) : Function.Injective (fun X : Matrix (Fin a) (Fin d) (ZMod r) => Mᵀ * X) := by
  intro X Y h
  ext i j
  have hj := congrArg (fun G : Matrix (Fin b) (Fin d) (ZMod r) => G.col j) h
  simp only [Matrix.col_mul_eq_mulVec_col] at hj
  exact congrFun (mulVec_transpose_injective M hM hj) i

open Classical in
private theorem rowSpace_card_sum (M : Matrix (Fin a) (Fin b) (ZMod r)) (hM : M.rank = a) :
    (∑ v : Fin b → ZMod r, if v ∈ rowSpace M then (1 : ℝ) else 0) = (r : ℝ) ^ a := by
  have hset : Finset.univ.filter (· ∈ rowSpace M) = Finset.univ.image Mᵀ.mulVec := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact Iff.symm (show v ∈ Set.range Mᵀ.mulVec ↔ v ∈ rowSpace M by
      rw [range_mulVec_transpose_eq_rowSpace]; rfl)
  rw [Finset.sum_boole, hset, Finset.card_image_of_injective _ (mulVec_transpose_injective M hM)]
  simp [ZMod.card]

private noncomputable def rowSpaceDensity (v : Fin b → ZMod r) : ℝ := by
  classical
  exact 𝔼 M ∈ fullRowRankSet r a b, if v ∈ rowSpace M then (1 : ℝ) else 0

private theorem rowSpaceDensity_nonzero_eq (v w : Fin b → ZMod r) (hv : v ≠ 0) (hw : w ≠ 0) :
    rowSpaceDensity (a := a) v = rowSpaceDensity (a := a) w := by
  classical
  have hvi : LinearIndependent (ZMod r) (fun _ : Unit => v) :=
    linearIndependent_unique_iff.mpr hv
  have hwi : LinearIndependent (ZMod r) (fun _ : Unit => w) :=
    linearIndependent_unique_iff.mpr hw
  obtain ⟨e, he⟩ := exists_linear_equiv_apply_of_independent hvi hwi
  have hvw : e v = w := he ()
  let E : Matrix (Fin a) (Fin b) (ZMod r) ≃ Matrix (Fin a) (Fin b) (ZMod r) :=
    Matrix.of.symm.trans ((Equiv.piCongrRight (fun _ : Fin a => e.toEquiv)).trans Matrix.of)
  have hrow (M : Matrix (Fin a) (Fin b) (ZMod r)) :
      rowSpace (E M) = (rowSpace M).map e.toLinearMap := by
    unfold rowSpace
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  unfold rowSpaceDensity
  apply Finset.expect_equiv E
  · intro M
    rw [mem_fullRowRankSet, mem_fullRowRankSet, ← M.finrank_span_range_row,
      ← (E M).finrank_span_range_row]
    change Module.finrank (ZMod r) (rowSpace M) = a ↔
      Module.finrank (ZMod r) (rowSpace (E M)) = a
    rw [hrow, ← (Submodule.equivMapOfInjective e.toLinearMap e.injective (rowSpace M)).finrank_eq]
  · intro M _
    rw [hrow, ← hvw]
    simp

private theorem rowSpaceDensity_le (hab : a ≤ b) (v : Fin b → ZMod r) (hv : v ≠ 0) :
    rowSpaceDensity (a := a) v ≤ (r : ℝ) ^ a / (r : ℝ) ^ b := by
  classical
  let p := rowSpaceDensity (r := r) (a := a) (b := b)
  let J : Finset (Fin b → ZMod r) := Finset.univ.erase 0
  have h1 : p 0 = 1 := by
    simp [p, rowSpaceDensity, Finset.expect_const (fullRowRankSet_nonempty hab)]
  have hp : p v ≤ 1 := by
    unfold p rowSpaceDensity
    calc
      _ ≤ 𝔼 _M ∈ fullRowRankSet r a b, (1 : ℝ) := by
        apply Finset.expect_le_expect
        intro M _
        split_ifs <;> norm_num
      _ = 1 := Finset.expect_const (fullRowRankSet_nonempty hab) _
  have htotal : (∑ w, p w) = (r : ℝ) ^ a := by
    unfold p rowSpaceDensity
    rw [← Finset.expect_sum_comm, ← Finset.expect_const (fullRowRankSet_nonempty (r := r) hab) ((r : ℝ) ^ a)]
    exact Finset.expect_congr rfl fun M hM => rowSpace_card_sum M ((mem_fullRowRankSet M).mp hM)
  have hcard : (J.card : ℝ) + 1 = (r : ℝ) ^ b := by
    have h := Finset.card_erase_add_one (Finset.mem_univ (0 : Fin b → ZMod r))
    exact_mod_cast (show J.card + 1 = r ^ b by simpa [J, ZMod.card] using h)
  have hrest : (∑ w ∈ J, p w) = J.card * p v := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro w hw
    exact rowSpaceDensity_nonzero_eq w v (Finset.ne_of_mem_erase hw) hv
  have hsplit := Finset.sum_erase_add Finset.univ p (Finset.mem_univ 0)
  change (∑ w ∈ J, p w) + p 0 = ∑ w, p w at hsplit
  rw [hrest, h1, htotal] at hsplit
  have hr : (0 : ℝ) < r := by exact_mod_cast (Fact.out : r.Prime).pos
  apply (le_div_iff₀ (pow_pos hr _)).mpr
  rw [← hcard]
  nlinarith only [hsplit, hp]

open Classical in
theorem nonzero_frequency_density_le (hab : a ≤ b)
    (Y : Matrix (Fin b) (Fin d) (ZMod r)) (hY : Y ≠ 0) :
    (𝔼 M ∈ fullRowRankSet r a b,
      if ∃ Z : Matrix (Fin a) (Fin d) (ZMod r), Mᵀ * Z = Y then (1 : ℝ) else 0) ≤
        (r : ℝ) ^ a / (r : ℝ) ^ b := by
  classical
  have hcol : ∃ j : Fin d, Y.col j ≠ 0 := by
    by_contra! h
    apply hY
    ext i j
    exact congrFun (h j) i
  obtain ⟨j, hj⟩ := hcol
  refine le_trans ?_ (rowSpaceDensity_le (a := a) hab (Y.col j) hj)
  unfold rowSpaceDensity
  apply Finset.expect_le_expect
  intro M _
  split_ifs with hM hSj hSj
  · rfl
  · exfalso
    obtain ⟨Z, hZ⟩ := hM
    apply hSj
    rw [← hZ, Matrix.col_mul_eq_mulVec_col, ← SetLike.mem_coe, ← range_mulVec_transpose_eq_rowSpace]
    exact ⟨Z.col j, rfl⟩
  · exact zero_le_one
  · exact le_rfl

end LevelledHE.Lib.Syndrome

end
