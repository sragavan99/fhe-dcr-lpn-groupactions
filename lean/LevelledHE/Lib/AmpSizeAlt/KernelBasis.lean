module

public import LevelledHE.Defs.Prefix
public import CslibFrontier.Foundations.LinearAlgebra.KernelVector
import Mathlib.Data.List.NodupEquivFin

/-! An executable ordered basis of the left kernel for a full-rank amplifier trial. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib.LinearAlgebra
open scoped Matrix

section Independence

variable {F : Type*} [Field F] [DecidableEq F] {d : ℕ}

/-- List the surviving vectors' indices in increasing order. -/
def nonzeroIndexList (N : Fin d → Fin d → F) : List (Fin d) :=
  (List.finRange d).filter fun i => decide (N i ≠ 0)

private def nonzeroIndices (N : Fin d → Fin d → F) : Finset (Fin d) :=
  Finset.univ.filter fun i => N i ≠ 0

private theorem mem_nonzeroIndices {N : Fin d → Fin d → F} {i : Fin d} :
    i ∈ nonzeroIndices N ↔ N i ≠ 0 := by
  simp [nonzeroIndices]

private theorem mem_nonzeroIndexList {N : Fin d → Fin d → F} {i : Fin d} :
    i ∈ nonzeroIndexList N ↔ i ∈ nonzeroIndices N := by
  simp [nonzeroIndexList, nonzeroIndices]

private theorem nonzeroIndexList_nodup (N : Fin d → Fin d → F) :
    (nonzeroIndexList N).Nodup :=
  (List.nodup_finRange _).filter _

private theorem length_nonzeroIndexList (N : Fin d → Fin d → F) :
    (nonzeroIndexList N).length = (nonzeroIndices N).card := by
  have hset : (nonzeroIndexList N).toFinset = nonzeroIndices N :=
    Finset.ext fun _ => List.mem_toFinset.trans mem_nonzeroIndexList
  rw [← hset, List.toFinset_card_of_nodup (nonzeroIndexList_nodup N)]

/-- In a zero linear combination of the family, all coefficients at nonzero vectors vanish. -/
private def IndependentNonzero (N : Fin d → Fin d → F) : Prop :=
  ∀ c : Fin d → F, ∑ i, c i • N i = 0 → ∀ i, N i ≠ 0 → c i = 0

omit [DecidableEq F] in
private theorem independentNonzero_single :
    IndependentNonzero (fun i : Fin d => (Pi.single i 1 : Fin d → F)) := by
  intro c hc i _
  simpa [Finset.sum_apply, Pi.single_apply, ite_mul] using congrFun hc i

private theorem independentNonzero_kernelStep {N : Fin d → Fin d → F}
    (hN : IndependentNonzero N) (a : Fin d → F) :
    IndependentNonzero (kernelStep a N) := by
  rcases sum_firstFlags_smul_eq (rowValues a N) N with ⟨hzero, hP⟩ | ⟨j, hj, _, hP⟩
  · have hstep : kernelStep a N = N := by
      funext i
      simp only [kernelStep, hzero, Pi.zero_apply, zero_div, zero_smul, sub_zero]
    rwa [hstep]
  · have hstep (i : Fin d) :
        kernelStep a N i =
          N i - (rowValues a N i / rowValues a N j) • N j := by
      rw [kernelStep, pivotVec, hP]
      rfl
    have hjzero : kernelStep a N j = 0 := by
      rw [hstep, div_self hj, one_smul, sub_self]
    intro c hc i hi
    have hiN : N i ≠ 0 := fun h => hi (by
      rw [hstep, rowValues, h, dotProduct_zero, zero_div, zero_smul, sub_zero])
    have hij : i ≠ j := fun h => hi (h.symm ▸ hjzero)
    let correction := ∑ l, c l * (rowValues a N l / rowValues a N j)
    let c' := fun l => c l - if l = j then correction else 0
    have heq : ∑ l, c' l • N l = ∑ l, c l • kernelStep a N l := by
      simp only [c', hstep, sub_smul, smul_sub, smul_smul, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul]
      simp [correction, ite_smul]
    have hci := hN c' (heq.trans hc) i hiN
    simpa [c', hij] using hci

private theorem independentNonzero_kernelBasisUpTo {q : ℕ}
    (A : Matrix (Fin q) (Fin d) F) (k : ℕ) :
    IndependentNonzero (kernelBasisUpTo A k) := by
  induction k with
  | zero => exact independentNonzero_single
  | succ k ih =>
    by_cases hk : k < q
    · rw [kernelBasisUpTo, dite_eq_left hk]
      exact independentNonzero_kernelStep ih _
    · rwa [kernelBasisUpTo, dite_eq_right hk]

private theorem IndependentNonzero.linearIndependent {N : Fin d → Fin d → F}
    (hN : IndependentNonzero N) :
    LinearIndependent F (fun i : nonzeroIndices N => N i) := by
  rw [Fintype.linearIndependent_iff]
  let s := nonzeroIndices N
  intro c hc
  let c' := fun i : Fin d => if h : i ∈ s then c ⟨i, h⟩ else 0
  have hcoeff (i : s) : c' i = c i := dite_eq_left i.property
  have heq : ∑ i, c' i • N i = ∑ i : s, c i • N i := by
    calc
      _ = ∑ i ∈ s, c' i • N i :=
        (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
          simp only [c', dite_eq_right hi, zero_smul]).symm
      _ = ∑ i : s, c' i • N i := Finset.sum_subtype s (fun _ => Iff.rfl) _
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [hcoeff]
  intro i
  have hi := hN c' (heq.trans hc) i (mem_nonzeroIndices.mp i.property)
  rwa [hcoeff] at hi

end Independence

section LeftKernel

variable {r d n : ℕ} [Fact r.Prime]

private theorem nonzero_kernelBasis_spec (A : Matrix (Fin d) (Fin n) (ZMod r)) :
    let N := kernelBasis Aᵀ
    let s := nonzeroIndices N
    LinearIndependent (ZMod r) (fun i : s => N i) ∧
      Submodule.span (ZMod r) (Set.range fun i : s => N i) = leftKernel A := by
  classical
  let N := kernelBasis Aᵀ
  let s := nonzeroIndices N
  have hker (i : Fin d) : N i ∈ leftKernel A := by
    apply LinearMap.mem_ker.mpr
    change N i ᵥ* A = 0
    simpa only [Matrix.mulVec_transpose] using mulVec_kernelBasis Aᵀ i
  refine ⟨(independentNonzero_kernelBasisUpTo Aᵀ n).linearIndependent, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    exact fun i => hker i
  · intro v hv
    change A.vecMulLinear v = 0 at hv
    have hv' : Aᵀ *ᵥ v = 0 := by rw [Matrix.mulVec_transpose]; exact hv
    obtain ⟨c, hc⟩ := exists_eq_sum_kernelBasis Aᵀ hv'
    rw [hc]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    by_cases hi : N i = 0
    · rw [show kernelBasis Aᵀ i = N i from rfl, hi]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, mem_nonzeroIndices.mpr hi⟩, rfl⟩

theorem length_nonzero_kernelBasis_add_rank (A : Matrix (Fin d) (Fin n) (ZMod r)) :
    (nonzeroIndexList (kernelBasis Aᵀ)).length + A.rank = d := by
  rw [length_nonzeroIndexList]
  obtain ⟨hlin, hspan⟩ := nonzero_kernelBasis_spec A
  have hcard := finrank_span_eq_card hlin
  rw [hspan, Fintype.card_coe] at hcard
  have h := A.vecMulLinear.finrank_range_add_finrank_ker
  rw [range_vecMulLinear, A.finrank_span_range_row, Module.finrank_fin_fun] at h
  change A.rank + Module.finrank (ZMod r) (leftKernel A) = d at h
  omega

end LeftKernel

/-- Compute the ordered left-kernel basis of a full-column-rank trial. A trial with a different
number of surviving vectors receives the zero matrix. -/
def trialLeftKernelBasis {r n : ℕ} [Fact r.Prime]
    (A : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)) :
    Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r) :=
  let N := kernelBasis Aᵀ
  let indices := nonzeroIndexList N
  if h : indices.length = 3 * n + 1 then
    Matrix.of fun i => N (indices.get ⟨i, h.symm ▸ i.isLt⟩)
  else 0

theorem trialLeftKernelBasis_spec {r n : ℕ} [Fact r.Prime]
    {A : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)} (hA : n ≤ A.rank) :
    IsLeftKernelBasis (trialLeftKernelBasis A) A := by
  let N := kernelBasis Aᵀ
  let indices := nonzeroIndexList N
  let s := nonzeroIndices N
  obtain ⟨hlin, hspan⟩ := nonzero_kernelBasis_spec A
  have hrank : A.rank ≤ n := by simpa only [Fintype.card_fin] using A.rank_le_card_width
  have hcount := length_nonzero_kernelBasis_add_rank A
  have hs : indices.length = 3 * n + 1 := by
    change indices.length + A.rank = 4 * n + 1 at hcount
    omega
  rw [trialLeftKernelBasis, dite_eq_left hs]
  let toSet : {i // i ∈ indices} ≃ s :=
    Equiv.subtypeEquivRight fun _ => mem_nonzeroIndexList
  let fromFin := List.Nodup.getEquiv indices (nonzeroIndexList_nodup N)
  let e := ((finCongr hs.symm).trans fromFin).trans toSet
  let f := fun i : s => N i
  change LinearIndependent (ZMod r) (f ∘ e) ∧
    Submodule.span (ZMod r) (Set.range (f ∘ e)) = leftKernel A
  refine ⟨hlin.comp e e.injective, ?_⟩
  rw [e.surjective.range_comp]
  exact hspan

theorem trialLeftKernelBasis_of_rank_lt {r n : ℕ} [Fact r.Prime]
    {A : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)} (hA : A.rank < n) :
    trialLeftKernelBasis A = 0 := by
  have hcount := length_nonzero_kernelBasis_add_rank A
  have hne : (nonzeroIndexList (kernelBasis Aᵀ)).length ≠ 3 * n + 1 := by omega
  rw [trialLeftKernelBasis, dite_eq_right hne]

end LevelledHE.Lib.AmpSizeAlt

end
