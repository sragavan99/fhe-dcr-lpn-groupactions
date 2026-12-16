module

public import LevelledHE.Lib.Syndrome.Rank
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Matrix.Basis

/-! Fourier expansion indexed by matrix frequencies, with uniform normalisation. -/

@[expose] public section

namespace LevelledHE.Lib.Syndrome

open Module Complex
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace

variable {r a b d : ℕ} [Fact r.Prime]

def matrixColumnPairing (Z : Matrix (Fin a) (Fin d) (ZMod r)) :
    Matrix (Fin a) (Fin d) (ZMod r) →+ ZMod r where
  toFun X := ∑ j, Z.col j ⬝ᵥ X.col j
  map_zero' := by simp
  map_add' X Y := by
    change (∑ j, Z.col j ⬝ᵥ (X.col j + Y.col j)) = _
    simp only [dotProduct_add, Finset.sum_add_distrib]

noncomputable def matrixChar (Z : Matrix (Fin a) (Fin d) (ZMod r)) :
    AddChar (Matrix (Fin a) (Fin d) (ZMod r)) ℂ :=
  AddChar.compAddMonoidHom (ZMod.stdAddChar (N := r)) (matrixColumnPairing Z)

@[simp] theorem matrixChar_zero_apply (X : Matrix (Fin a) (Fin d) (ZMod r)) :
    matrixChar 0 X = 1 := by
  simp [matrixChar, matrixColumnPairing]

theorem matrixChar_mul (M : Matrix (Fin a) (Fin b) (ZMod r))
    (Z : Matrix (Fin a) (Fin d) (ZMod r)) (G : Matrix (Fin b) (Fin d) (ZMod r)) :
    matrixChar Z (M * G) = matrixChar (Mᵀ * Z) G := by
  simp only [matrixChar, AddChar.compAddMonoidHom_apply]
  congr 1
  change (∑ j, Z.col j ⬝ᵥ (M * G).col j) =
    ∑ j, (Mᵀ * Z).col j ⬝ᵥ G.col j
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.col_mul_eq_mulVec_col, Matrix.col_mul_eq_mulVec_col, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private theorem matrixChar_injective :
    Function.Injective (matrixChar (r := r) (a := a) (d := d)) := by
  classical
  intro Z W h
  ext i j
  have hsingle (X : Matrix (Fin a) (Fin d) (ZMod r)) :
      matrixColumnPairing X (Matrix.single i j 1) = X i j := by
    change (∑ j', ∑ i', X i' j' * Matrix.single i j (1 : ZMod r) i' j') = X i j
    simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  have hcol := DFunLike.congr_fun h (Matrix.single i j 1)
  simp only [matrixChar, AddChar.compAddMonoidHom_apply, hsingle] at hcol
  exact ZMod.injective_stdAddChar hcol

private noncomputable def matrixFourierBasis :
    Basis (Matrix (Fin a) (Fin d) (ZMod r)) ℂ
      (Matrix (Fin a) (Fin d) (ZMod r) → ℂ) :=
  let e := Equiv.ofBijective matrixChar
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨matrixChar_injective, AddChar.card_eq.symm⟩)
  (AddChar.complexBasis _).reindex e.symm

private theorem matrixFourierBasis_apply (Z : Matrix (Fin a) (Fin d) (ZMod r)) :
    matrixFourierBasis Z = (matrixChar Z : Matrix (Fin a) (Fin d) (ZMod r) → ℂ) := by
  simp [matrixFourierBasis, Basis.reindex_apply]

noncomputable def matrixFourier (f : Matrix (Fin a) (Fin d) (ZMod r) → ℂ)
    (Z : Matrix (Fin a) (Fin d) (ZMod r)) : ℂ :=
  𝔼 X, conj (matrixChar Z X) * f X

theorem matrixFourier_zero (f : Matrix (Fin a) (Fin d) (ZMod r) → ℂ) :
    matrixFourier f 0 = 𝔼 X, f X := by simp [matrixFourier]

private theorem expect_conj_matrixChar_mul (Z W : Matrix (Fin a) (Fin d) (ZMod r)) :
    (𝔼 X, conj (matrixChar Z X) * matrixChar W X) = if Z = W then 1 else 0 := by
  classical
  simpa only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply,
    matrixChar_injective.eq_iff, mul_comm (matrixChar W _)] using AddChar.wInner_cWeight_eq_boole (matrixChar Z) (matrixChar W)

theorem matrixFourier_sum (c : Matrix (Fin a) (Fin d) (ZMod r) → ℂ)
    (Z : Matrix (Fin a) (Fin d) (ZMod r)) :
    matrixFourier (fun X => ∑ W, c W * matrixChar W X) Z = c Z := by
  classical
  unfold matrixFourier
  simp_rw [Finset.mul_sum, mul_left_comm (conj _) (c _)]
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect, expect_conj_matrixChar_mul, mul_ite, mul_one, mul_zero]
  simp

theorem matrixFourier_expansion (f : Matrix (Fin a) (Fin d) (ZMod r) → ℂ)
    (X : Matrix (Fin a) (Fin d) (ZMod r)) :
    (∑ Z, matrixFourier f Z * matrixChar Z X) = f X := by
  let B := matrixFourierBasis (r := r) (a := a) (d := d)
  have hfun : (fun X => ∑ Z, B.repr f Z * matrixChar Z X) = f := by
    funext X
    have h := congrFun (B.sum_repr f) X
    simpa only [Fintype.sum_apply, Pi.smul_apply, smul_eq_mul, matrixFourierBasis_apply, B] using h
  have hcoeff : ∀ Z, matrixFourier f Z = B.repr f Z := by
    intro Z
    have h := matrixFourier_sum (B.repr f) Z
    rw [hfun] at h
    exact h
  simp_rw [hcoeff]
  exact congrFun hfun X

theorem matrixFourier_precomp_mul (M : Matrix (Fin a) (Fin b) (ZMod r))
    (f : Matrix (Fin a) (Fin d) (ZMod r) → ℂ) (Y : Matrix (Fin b) (Fin d) (ZMod r)) :
    matrixFourier (fun X => f (M * X)) Y =
      ∑ Z, if Mᵀ * Z = Y then matrixFourier f Z else 0 := by
  classical
  unfold matrixFourier at ⊢
  change (𝔼 X, conj (matrixChar Y X) * f (M * X)) =
    ∑ Z, if Mᵀ * Z = Y then matrixFourier f Z else 0
  conv_lhs =>
    enter [2, X, 2]
    rw [← matrixFourier_expansion f (M * X)]
  simp_rw [matrixChar_mul, Finset.mul_sum, mul_left_comm (conj _) (matrixFourier f _)]
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect, expect_conj_matrixChar_mul, mul_ite, mul_one, mul_zero, eq_comm]

theorem matrixFourier_energy (f : Matrix (Fin a) (Fin d) (ZMod r) → ℂ) :
    (𝔼 X, ‖f X‖ ^ 2) = ∑ Z, ‖matrixFourier f Z‖ ^ 2 := by
  have hexp : (𝔼 X, conj (f X) * f X) =
      ∑ Z, conj (matrixFourier f Z) * matrixFourier f Z := by
    calc
      _ = 𝔼 X, (∑ Z, conj (matrixFourier f Z * matrixChar Z X)) * f X := by
        simp_rw [← map_sum, matrixFourier_expansion]
      _ = ∑ Z, conj (matrixFourier f Z) * matrixFourier f Z := by
        simp_rw [Finset.sum_mul, map_mul, mul_assoc]
        rw [Finset.expect_sum_comm]
        simp_rw [← Finset.mul_expect, matrixFourier]
  have h := congrArg Complex.re hexp
  simp_rw [mul_comm (conj _) _, Complex.mul_conj'] at h
  simp only [Fintype.expect_eq_sum_div_card, Complex.div_natCast_re, Complex.re_sum,
    ← Complex.ofReal_pow, Complex.ofReal_re] at h ⊢
  exact h

end LevelledHE.Lib.Syndrome

end
