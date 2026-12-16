module

public import LevelledHE.Lib.Syndrome.Fourier
public import LevelledHE.Lib.Syndrome.RowSpace
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Mean preservation and contraction of the centred Fourier spectrum under compression. -/

@[expose] public section

namespace LevelledHE.Lib.Syndrome

open scoped BigOperators Matrix

variable {r a b d : ℕ} [Fact r.Prime]

noncomputable def compressComplex (f : Matrix (Fin a) (Fin d) (ZMod r) → ℂ)
    (G : Matrix (Fin b) (Fin d) (ZMod r)) : ℂ :=
  𝔼 M ∈ fullRowRankSet r a b, f (M * G)

open Classical in
private noncomputable def pushCoeff
    (M : Matrix (Fin a) (Fin b) (ZMod r)) (c : Matrix (Fin a) (Fin d) (ZMod r) → ℂ)
    (Y : Matrix (Fin b) (Fin d) (ZMod r)) : ℂ :=
  ∑ Z, if Mᵀ * Z = Y then c Z else 0

private theorem matrixFourier_compressComplex (f : Matrix (Fin a) (Fin d) (ZMod r) → ℂ)
    (Y : Matrix (Fin b) (Fin d) (ZMod r)) :
    matrixFourier (compressComplex f) Y =
      𝔼 M ∈ fullRowRankSet r a b, pushCoeff M (matrixFourier f) Y := by
  rw [matrixFourier]
  simp_rw [compressComplex, Finset.mul_expect]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun M _ => matrixFourier_precomp_mul M f Y

theorem compressComplex_expect (hab : a ≤ b) (f : Matrix (Fin a) (Fin d) (ZMod r) → ℂ) :
    (𝔼 G : Matrix (Fin b) (Fin d) (ZMod r), compressComplex f G) = 𝔼 X, f X := by
  classical
  rw [← matrixFourier_zero (compressComplex f), ← matrixFourier_zero f,
    matrixFourier_compressComplex]
  calc
    _ = 𝔼 _M ∈ fullRowRankSet r a b, matrixFourier f 0 := by
      refine Finset.expect_congr rfl fun M hM => ?_
      have hinj : Function.Injective (fun Z : Matrix (Fin a) (Fin d) (ZMod r) => Mᵀ * Z) :=
        mul_transpose_injective_of_rank_eq_height M ((mem_fullRowRankSet M).mp hM)
      have hzero (Z : Matrix (Fin a) (Fin d) (ZMod r)) : Mᵀ * Z = 0 ↔ Z = 0 := by
        rw [← Matrix.mul_zero Mᵀ, hinj.eq_iff]
      simp [pushCoeff, hzero]
    _ = _ := Finset.expect_const (fullRowRankSet_nonempty hab) _

private theorem pushCoeff_energy (M : Matrix (Fin a) (Fin b) (ZMod r)) (hM : M.rank = a)
    (c : Matrix (Fin a) (Fin d) (ZMod r) → ℂ) :
    (∑ Y, ‖pushCoeff M c Y‖ ^ 2) = ∑ Z, ‖c Z‖ ^ 2 := by
  classical
  have hinj : Function.Injective (fun Z : Matrix (Fin a) (Fin d) (ZMod r) => Mᵀ * Z) :=
    mul_transpose_injective_of_rank_eq_height M hM
  have hnorm (Y : Matrix (Fin b) (Fin d) (ZMod r)) :
      ‖pushCoeff M c Y‖ ^ 2 = ∑ Z, if Mᵀ * Z = Y then ‖c Z‖ ^ 2 else 0 := by
    by_cases hY : ∃ Z, Mᵀ * Z = Y
    · obtain ⟨Z₀, rfl⟩ := hY
      simp [pushCoeff, hinj.eq_iff]
    · have hmiss : ∀ Z : Matrix (Fin a) (Fin d) (ZMod r), Mᵀ * Z ≠ Y :=
        fun Z hZ => hY ⟨Z, hZ⟩
      simp [pushCoeff, hmiss]
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  simp

private theorem norm_sq_expect_pushCoeff_le (hab : a ≤ b)
    (c : Matrix (Fin a) (Fin d) (ZMod r) → ℂ)
    (Y : Matrix (Fin b) (Fin d) (ZMod r)) (hY : Y ≠ 0) :
    ‖𝔼 M ∈ fullRowRankSet r a b, pushCoeff M c Y‖ ^ 2 ≤
      ((r : ℝ) ^ a / (r : ℝ) ^ b) * 𝔼 M ∈ fullRowRankSet r a b, ‖pushCoeff M c Y‖ ^ 2 := by
  classical
  let I (M : Matrix (Fin a) (Fin b) (ZMod r)) : ℝ :=
    if ∃ Z : Matrix (Fin a) (Fin d) (ZMod r), Mᵀ * Z = Y then 1 else 0
  have hI (M : Matrix (Fin a) (Fin b) (ZMod r)) : I M ^ 2 = I M := by
    by_cases h : ∃ Z : Matrix (Fin a) (Fin d) (ZMod r), Mᵀ * Z = Y
    · simp [I, h]
    · simp [I, h]
  have hmul (M : Matrix (Fin a) (Fin b) (ZMod r)) :
      I M * ‖pushCoeff M c Y‖ = ‖pushCoeff M c Y‖ := by
    by_cases h : ∃ Z : Matrix (Fin a) (Fin d) (ZMod r), Mᵀ * Z = Y
    · simp [I, h]
    · have hmiss : ∀ Z : Matrix (Fin a) (Fin d) (ZMod r), Mᵀ * Z ≠ Y :=
        fun Z hZ => h ⟨Z, hZ⟩
      simp [I, pushCoeff, hmiss]
  calc
    _ ≤ (𝔼 M ∈ fullRowRankSet r a b, ‖pushCoeff M c Y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) _
    _ = (𝔼 M ∈ fullRowRankSet r a b, I M * ‖pushCoeff M c Y‖) ^ 2 := by
      simp only [hmul]
    _ ≤ (𝔼 M ∈ fullRowRankSet r a b, I M ^ 2) *
        𝔼 M ∈ fullRowRankSet r a b, ‖pushCoeff M c Y‖ ^ 2 :=
      Finset.expect_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
      simp only [hI]
      exact mul_le_mul_of_nonneg_right (nonzero_frequency_density_le hab Y hY)
        (Finset.expect_nonneg fun _ _ => sq_nonneg _)

theorem compressComplex_energy_le (hab : a ≤ b)
    (f : Matrix (Fin a) (Fin d) (ZMod r) → ℂ) (hf : (𝔼 X, f X) = 0) :
    (𝔼 G : Matrix (Fin b) (Fin d) (ZMod r), ‖compressComplex f G‖ ^ 2) ≤
      ((r : ℝ) ^ a / (r : ℝ) ^ b) * 𝔼 X, ‖f X‖ ^ 2 := by
  classical
  rw [matrixFourier_energy, matrixFourier_energy]
  calc
    _ ≤ ∑ Y, ((r : ℝ) ^ a / (r : ℝ) ^ b) *
          𝔼 M ∈ fullRowRankSet r a b, ‖pushCoeff M (matrixFourier f) Y‖ ^ 2 := by
      refine Finset.sum_le_sum fun Y _ => ?_
      by_cases hY : Y = 0
      · subst Y
        rw [matrixFourier_zero, compressComplex_expect hab, hf]
        simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
        positivity
      · rw [matrixFourier_compressComplex]
        exact norm_sq_expect_pushCoeff_le hab (matrixFourier f) Y hY
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.expect_sum_comm]
      rw [← Finset.expect_const (fullRowRankSet_nonempty (r := r) hab)
        (∑ Z, ‖matrixFourier f Z‖ ^ 2)]
      congr 1
      exact Finset.expect_congr rfl fun M hM =>
        pushCoeff_energy M ((mem_fullRowRankSet M).mp hM) _

end LevelledHE.Lib.Syndrome

end
