module

public import LevelledHE.Defs.G.Procedures
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import LevelledHE.Sanity.P2.Quantum
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing

@[expose] public section

namespace LevelledHE.Lib.GSetup

open P2 Cslib Cslib.Quantum Matrix
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

/-- Run a binary test selected by the classical outcome of a quantum operation. -/
noncomputable def testLaw {A ι : Type*} [Fintype ι] [DecidableEq ι]
    (law : PMF (A × Density ι)) (M : A → POVM Bool ι) : PMF Bool :=
  law.bind fun (a, state) => (M a).measureDensity state.val state.property

/-- A conditional quantum operation pulls binary output tests back to input POVMs. -/
def HasPOVMSemantics {A ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (run : Density ι → PMF (A × Density κ)) : Prop :=
  ∀ M : A → POVM Bool κ, ∃ N : POVM Bool ι, ∀ ρ,
    testLaw (run ρ) M = N.measureDensity ρ.val ρ.property

namespace HasPOVMSemantics

variable {A B ι κ τ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype τ] [DecidableEq τ]

theorem pure (a : A) :
    HasPOVMSemantics (fun ρ : Density ι => PMF.pure (a, ρ)) := by
  intro M
  exact ⟨M a, fun ρ => PMF.pure_bind (a, ρ) _⟩

theorem map {run : Density ι → PMF (A × Density κ)}
    (h : HasPOVMSemantics run) (f : A → B) :
    HasPOVMSemantics (fun ρ => (run ρ).map fun (a, σ) => (f a, σ)) := by
  intro M
  obtain ⟨N, hN⟩ := h (M ∘ f)
  exact ⟨N, fun ρ => by rw [testLaw, PMF.bind_map]; exact hN ρ⟩

theorem bind {run : Density ι → PMF (A × Density κ)}
    {next : A → Density κ → PMF (B × Density τ)}
    (h : HasPOVMSemantics run) (hn : ∀ a, HasPOVMSemantics (next a)) :
    HasPOVMSemantics (fun ρ => (run ρ).bind fun (a, σ) => next a σ) := by
  classical
  intro M
  choose N hN using fun a => hn a M
  obtain ⟨P, hP⟩ := h N
  refine ⟨P, fun ρ => ?_⟩
  rw [testLaw, PMF.bind_bind, ← hP, testLaw]
  congr 1
  funext ⟨a, σ⟩
  exact hN a σ

theorem unitary (a : A) (U : unitaryGroup ι ℂ) :
    HasPOVMSemantics (fun ρ : Density ι => PMF.pure (a, ρ.applyUnitary U)) := by
  intro M
  refine ⟨(M a).comap U.val U.property, fun ρ => ?_⟩
  rw [testLaw, PMF.pure_bind]
  ext b
  simp only [POVM.measureDensity_apply, P2.Density.applyUnitary]
  rw [POVM.densityProb_comap U.property, densityConj_apply, star_eq_conjTranspose]

theorem measure [Fintype A] [DecidableEq A] (f : ι → A) :
    HasPOVMSemantics (fun ρ : Density ι => ρ.measure f) := by
  intro M
  refine ⟨POVM.afterRead f M, fun ρ => ?_⟩
  rw [POVM.measureDensity_afterRead]
  simp only [testLaw, Density.measure]
  rw [← PMF.bindOnSupport_eq_bind, PMF.bindOnSupport_bindOnSupport]
  simp only [PMF.bindOnSupport_eq_bind, PMF.pure_bind]

theorem reindex (a : A) (e : κ ≃ ι) :
    HasPOVMSemantics (fun ρ : Density ι => PMF.pure (a, ρ.reindex e)) := by
  intro M
  let N : POVM Bool ι := {
    effect := fun b => (M a).effect b |>.submatrix e.symm e.symm
    posSemidef := fun b => (M a).posSemidef b |>.submatrix e.symm
    sum_effect := by
      have h := congrArg (fun E : Matrix κ κ ℂ => E.submatrix e.symm e.symm)
        (M a).sum_effect
      rw [Fintype.sum_bool]
      rw [Fintype.sum_bool, submatrix_one_equiv] at h
      exact h }
  refine ⟨N, fun ρ => ?_⟩
  rw [testLaw, PMF.pure_bind]
  ext b
  simp only [POVM.measureDensity_apply, POVM.densityProb, N, Density.reindex]
  have hE : (M a).effect b = (((M a).effect b).submatrix e.symm e.symm).submatrix e e := by
    ext i j
    simp
  nth_rw 1 [hE]
  rw [submatrix_mul_equiv]
  congr 2
  simp only [Matrix.trace, Matrix.diag_apply, submatrix_apply]
  exact e.sum_comp (fun i => (((M a).effect b).submatrix e.symm e.symm * ρ.val) i i)

theorem discardSecond (a : A) :
    HasPOVMSemantics (fun ρ : Density (ι × κ) => PMF.pure (a, ρ.discardSecond)) := by
  intro M
  let N : POVM Bool (ι × κ) := {
    effect := fun b => (M a).effect b ⊗ₖ (1 : Matrix κ κ ℂ)
    posSemidef := fun b => ((M a).posSemidef b).kronecker PosSemidef.one
    sum_effect := by
      rw [Fintype.sum_bool, ← add_kronecker, ← Fintype.sum_bool, (M a).sum_effect,
        one_kronecker_one] }
  refine ⟨N, fun ρ => ?_⟩
  rw [testLaw, PMF.pure_bind]
  ext b
  simp only [POVM.measureDensity_apply, POVM.densityProb, N, Density.discardSecond]
  rw [trace_kronecker_one_mul]

theorem appendBasis (a : A) (x : κ) :
    HasPOVMSemantics (fun ρ : Density ι => PMF.pure (a, ρ.tensor (Density.basis x))) := by
  intro M
  let e (i : ι) : ι × κ := (i, x)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  let N : POVM Bool ι := {
    effect := fun b => ((M a).effect b).submatrix e e
    posSemidef := fun b => ((M a).posSemidef b).submatrix e
    sum_effect := by
      have h := congrArg (fun E : Matrix (ι × κ) (ι × κ) ℂ => E.submatrix e e)
        (M a).sum_effect
      rw [Fintype.sum_bool]
      rw [Fintype.sum_bool, submatrix_one e he] at h
      exact h }
  refine ⟨N, fun ρ => ?_⟩
  rw [testLaw, PMF.pure_bind]
  ext b
  simp only [POVM.measureDensity_apply, POVM.densityProb, N, Density.tensor]
  congr 2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Sanity.P2.Quantum.basis_entry, e]
  simp [mul_ite, ite_and]

theorem mixture [Fintype A] (law : PMF A) {run : A → Density ι → PMF (B × Density κ)}
    (h : ∀ a, HasPOVMSemantics (run a)) :
    HasPOVMSemantics (fun ρ => law.bind fun a => run a ρ) := by
  classical
  intro M
  choose N hN using fun a => h a M
  refine ⟨POVM.mixture law N, fun ρ => ?_⟩
  rw [testLaw, PMF.bind_bind, POVM.measureDensity_mixture]
  congr 1
  funext a
  exact hN a ρ

end HasPOVMSemantics

end LevelledHE.Lib.GSetup
end
