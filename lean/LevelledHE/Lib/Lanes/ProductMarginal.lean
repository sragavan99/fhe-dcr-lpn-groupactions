module

public import CslibFrontier.Probability.Product

/-! Marginals of product probability laws on a subset of the coordinates. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib.Probability MeasureTheory
open scoped ENNReal

private theorem product_rectangle {ι : Type} [Fintype ι] {α : ι → Type}
    [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (E : ∀ i, Set (α i)) :
    (PMF.pi p).toOuterMeasure (Set.pi Set.univ E) = ∏ i, (p i).toOuterMeasure (E i) := by
  let (i : ι) : MeasurableSpace (α i) := ⊤
  let (i : ι) : MeasurableSingletonClass (α i) := ⟨fun _ => trivial⟩
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toMeasure_pi, Measure.pi_pi]
  exact Finset.prod_congr rfl (fun i _ => (p i).toMeasure_apply_eq_toOuterMeasure (E i))

/-- Injective selection of coordinates from a product law gives their product marginals. -/
theorem pi_map_coordinates {ι κ : Type} [Fintype ι] [Fintype κ] {α : ι → Type}
    [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (e : κ ↪ ι) :
    (PMF.pi p).map (fun x j => x (e j)) = PMF.pi (fun j => p (e j)) := by
  classical
  ext x
  let E (i : ι) : Set (α i) := {a | ∀ j : κ, ∀ h : e j = i, (h ▸ x j : α i) = a}
  have hpre : (fun (v : ∀ i, α i) j => v (e j)) ⁻¹' {x} = Set.pi Set.univ E := by
    ext v
    constructor
    · intro hv i _ j hj
      change (fun k => v (e k)) = x at hv
      subst i
      exact (congrFun hv j).symm
    · intro hv
      change (fun k => v (e k)) = x
      funext j
      exact (hv (e j) (Set.mem_univ _) j rfl).symm
  let I : Finset ι := Finset.univ.map e
  have hE (j : κ) : E (e j) = {x j} := by
    ext a
    constructor
    · intro ha
      exact (ha j rfl).symm
    · intro ha k hk
      obtain rfl := e.injective hk
      exact ha.symm
  calc
    _ = (PMF.pi p).toOuterMeasure ((fun (v : ∀ i, α i) j => v (e j)) ⁻¹' {x}) := by
      rw [← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
    _ = ∏ i, (p i).toOuterMeasure (E i) := by rw [hpre, product_rectangle]
    _ = ∏ i ∈ I, (p i).toOuterMeasure (E i) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ I)
      intro i _ hi
      have hEi : E i = Set.univ := by
        apply Set.eq_univ_of_forall
        intro a j hj
        exact (hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)).elim
      rw [hEi, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
    _ = _ := by
      dsimp only [I]
      rw [Finset.prod_map, PMF.pi_apply]
      exact Finset.prod_congr rfl fun j _ => by rw [hE, PMF.toOuterMeasure_apply_singleton]

end LevelledHE.Lib.Lanes

end
