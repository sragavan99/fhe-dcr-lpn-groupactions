module

public import LevelledHE.Sanity.P2.Quantum
public import LevelledHE.Defs.P2.Procedures

@[expose] public section

namespace LevelledHE.Lib.GInfra

open LevelledHE.P2 (Density QWord)
open Cslib.Quantum Matrix
open scoped Kronecker

section
variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem applyUnitary_tensor (ρ : Density ι) (σ : Density κ) (U : unitaryGroup ι ℂ) :
    (ρ.tensor σ).applyUnitary (onFirst U) = (ρ.applyUnitary U).tensor σ := by
  apply Subtype.ext
  change (onFirst (κ := κ) U).val * (ρ.val ⊗ₖ σ.val) * star (onFirst (κ := κ) U).val =
    (U.val * ρ.val * star U.val) ⊗ₖ σ.val
  simp only [coe_onFirst, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, one_mul, mul_one]

theorem applyUnitary_reindex (ρ : Density ι) (U : unitaryGroup ι ℂ) (e : κ ≃ ι) :
    (ρ.reindex e).applyUnitary (reindexUnitary e.symm U) = (ρ.applyUnitary U).reindex e := by
  apply Subtype.ext
  simp only [P2.Density.applyUnitary, P2.Density.reindex, reindexUnitary_coe,
    Equiv.symm_symm, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv]

omit [DecidableEq ι] [DecidableEq κ] in
theorem density_reindex_trans [Fintype τ] (ρ : Density ι) (e : κ ≃ ι) (f : τ ≃ κ) :
    (ρ.reindex e).reindex f = ρ.reindex (f.trans e) := rfl

omit [DecidableEq ι] in
theorem density_reindex_refl (ρ : Density ι) : ρ.reindex (Equiv.refl ι) = ρ := rfl

private theorem measure_pmfs {A : Type*} [DecidableEq A] (ρ : Density ι) (f : ι → A) :
    ∃ (law : PMF A) (post : A → Density ι),
      ρ.measure f = law.map (fun a => (a, post a)) ∧
      ∀ a, classicalDensityBranch f a ρ.val = (law a).toReal • (post a).val := by
  classical
  let law := (POVM.basis.measureDensity ρ.val ρ.property).map f
  let post (a : A) : Density ι :=
    if h : a ∈ law.support then
      ⟨normalizeDensity (classicalDensityBranch f a ρ.val),
        isDensityMatrix_normalize_classicalDensityBranch f ρ.val ρ.property a h⟩
    else ρ
  have branches a : classicalDensityBranch f a ρ.val = (law a).toReal • (post a).val := by
    by_cases h : a ∈ law.support
    · simp only [post, dite_eq_left h, law, map_measureDensity_basis_apply,
        ENNReal.toReal_ofReal (trace_classicalDensityBranch_pos_of_mem_support f ρ.val ρ.property a h).le]
      exact (trace_smul_normalizeDensity
        (classicalDensityBranch_posSemidef f a ρ.property.posSemidef)).symm
    · have hz : law a = 0 := not_not.mp (by simpa only [PMF.mem_support_iff] using h)
      rw [hz, ENNReal.toReal_zero, zero_smul]
      exact classicalDensityBranch_eq_zero_of_not_mem_support f ρ.val ρ.property a h
  exact ⟨law, post, Sanity.P2.Quantum.measure_of_branches ρ f law post branches, branches⟩

theorem measure_tensor {A : Type*} [DecidableEq A] (ρ : Density ι) (σ : Density κ) (f : ι → A) :
    (ρ.tensor σ).measure (fun x => f x.1) =
      (ρ.measure f).map (fun (a, post) => (a, post.tensor σ)) := by
  obtain ⟨law, post, hmeasure, hbranch⟩ := measure_pmfs ρ f
  rw [hmeasure, PMF.map_comp]
  apply Sanity.P2.Quantum.measure_of_branches
  intro a
  ext i j
  rw [classicalDensityBranch_apply]
  change (if f i.1 = a ∧ f j.1 = a then ρ.val i.1 j.1 * σ.val i.2 j.2 else 0) =
    (law a).toReal • ((post a).val i.1 j.1 * σ.val i.2 j.2)
  rw [← smul_mul_assoc]
  change _ = ((law a).toReal • (post a).val) i.1 j.1 * σ.val i.2 j.2
  rw [← hbranch, classicalDensityBranch_apply]
  split_ifs <;> simp_all

theorem measure_reindex {A : Type*} [DecidableEq A] (ρ : Density ι) (e : κ ≃ ι) (f : ι → A) :
    (ρ.reindex e).measure (f ∘ e) =
      (ρ.measure f).map (fun (a, post) => (a, post.reindex e)) := by
  obtain ⟨law, post, hmeasure, hbranch⟩ := measure_pmfs ρ f
  rw [hmeasure, PMF.map_comp]
  apply Sanity.P2.Quantum.measure_of_branches
  intro a
  ext i j
  rw [classicalDensityBranch_apply]
  change (if f (e i) = a ∧ f (e j) = a then ρ.val (e i) (e j) else 0) =
    ((law a).toReal • (post a).val) (e i) (e j)
  rw [← hbranch, classicalDensityBranch_apply]

omit [DecidableEq ι] [DecidableEq κ] in
theorem density_discardSecond_tensor (ρ : Density ι) (σ : Density κ) :
    (ρ.tensor σ).discardSecond = ρ := by
  apply Subtype.ext
  change partialTraceRight (ρ.val ⊗ₖ σ.val) = ρ.val
  rw [partialTraceRight_kronecker, σ.property.trace_eq_one, one_smul]

end

theorem place_eq_reindex_onFirst {n k : ℕ} (wires : Fin k ↪ Fin n) (U : Gate k) :
    place wires U = reindexUnitary (splitEquiv wires).symm (onFirst U) := by
  apply Subtype.ext
  simp only [reindexUnitary_coe, Equiv.symm_symm, coe_onFirst]
  rfl

/-- Placing a local gate acts separately on the ordinary tensor factors. -/
theorem applyUnitary_place_tensor {n k : ℕ} (wires : Fin k ↪ Fin n) (U : Gate k)
    (ρ : Density (QWord k)) (σ : Density (P2.OutsideWires wires)) :
    ((ρ.tensor σ).reindex (splitEquiv wires)).applyUnitary (place wires U) =
      ((ρ.applyUnitary U).tensor σ).reindex (splitEquiv wires) := by
  rw [place_eq_reindex_onFirst, applyUnitary_reindex, applyUnitary_tensor]

/-- Nested placements are the same as placement on the composed ordered wire embeddings. -/
theorem place_trans {n m k : ℕ} (inner : Fin k ↪ Fin n) (outer : Fin n ↪ Fin m)
    (U : Gate k) : place outer (place inner U) = place (inner.trans outer) U := by
  apply Subtype.ext
  ext y x
  rw [place_apply, place_apply, place_apply]
  have heq :
      (∀ j, (¬∃ i, outer i = j) → y j = x j) ∧
        (∀ j, (¬∃ i, inner i = j) → y (outer j) = x (outer j)) ↔
      (∀ j, (¬∃ i, (inner.trans outer) i = j) → y j = x j) := by
    constructor
    · rintro ⟨hout, hin⟩ j hj
      by_cases hj' : ∃ i, outer i = j
      · obtain ⟨i, rfl⟩ := hj'
        exact hin i (fun ⟨k, hk⟩ => hj ⟨k, congrArg outer hk⟩)
      · exact hout j hj'
    · intro h
      refine ⟨fun j hj => h j (fun ⟨i, hi⟩ => hj ⟨inner i, hi⟩), ?_⟩
      exact fun j hj => h (outer j) (fun ⟨i, hi⟩ => hj ⟨i, outer.injective hi⟩)
  simp only [ite_and, ← heq]
  rfl

end LevelledHE.Lib.GInfra
end
