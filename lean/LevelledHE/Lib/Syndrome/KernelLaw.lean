module

public import LevelledHE.Lib.Syndrome.Symmetry
import CslibFrontier.Probability.PMF.UniformSubset

/-! The marginal law of an ordered basis of a uniform matrix's left kernel. -/

@[expose] public section

namespace LevelledHE.Lib.Syndrome

open Cslib Cslib.Probability
open scoped ENNReal Matrix

variable {r k d n : ℕ} [Fact r.Prime]

private theorem finrank_leftKernel
    (A : Matrix (Fin d) (Fin n) (ZMod r)) (hA : A.rank = n) (hd : k + n = d) :
    Module.finrank (ZMod r) (leftKernel A) = k := by
  have h := A.vecMulLinear.finrank_range_add_finrank_ker
  rw [range_vecMulLinear] at h
  change Module.finrank (ZMod r) (Submodule.span (ZMod r) (Set.range A.row)) +
    Module.finrank (ZMod r) (leftKernel A) = _ at h
  rw [A.finrank_span_range_row, hA, Module.finrank_fin_fun] at h
  omega

private theorem isLeftKernelBasis_iff
    (A : Matrix (Fin d) (Fin n) (ZMod r)) (hA : A.rank = n) (hd : k + n = d)
    (G : Matrix (Fin k) (Fin d) (ZMod r)) :
    IsLeftKernelBasis G A ↔ G.rank = k ∧ G * A = 0 := by
  have hmem : Submodule.span (ZMod r) (Set.range G.row) ≤ leftKernel A ↔ G * A = 0 := by
    rw [Submodule.span_le, Set.range_subset_iff]
    constructor
    · intro h
      ext i j
      have hi : Matrix.vecMul (G i) A = 0 := LinearMap.mem_ker.mp (h i)
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun hi j
    · intro h i
      apply LinearMap.mem_ker.mpr
      ext j
      have hij := congrFun (congrFun h i) j
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hij
  unfold IsLeftKernelBasis
  change LinearIndependent (ZMod r) G.row ∧ _ ↔ _
  rw [row_independent_iff_rank]
  refine and_congr_right fun hG => ⟨fun h => hmem.mp h.le, fun h => ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq (hmem.mpr h)
  rw [G.finrank_span_range_row, hG, finrank_leftKernel A hA hd]

private theorem exists_leftKernelBasis
    (A : Matrix (Fin d) (Fin n) (ZMod r)) (hA : A.rank = n) (hd : k + n = d) :
    ∃ G : Matrix (Fin k) (Fin d) (ZMod r), IsLeftKernelBasis G A := by
  classical
  let B := Module.finBasisOfFinrankEq (ZMod r) (leftKernel A) (finrank_leftKernel A hA hd)
  let G := Matrix.of ((leftKernel A).subtype ∘ B)
  refine ⟨G, ?_, ?_⟩
  · exact B.linearIndependent.map' (leftKernel A).subtype (Submodule.ker_subtype _)
  · change Submodule.span (ZMod r) (Set.range ((leftKernel A).subtype ∘ B)) = _
    rw [Set.range_comp, ← Submodule.map_span, B.span_eq, Submodule.map_top,
      Submodule.range_subtype]

private def mulRightEquiv
    (U V : Matrix (Fin d) (Fin d) (ZMod r)) (h₁ : U * V = 1) (h₂ : V * U = 1) :
    Matrix (Fin k) (Fin d) (ZMod r) ≃ Matrix (Fin k) (Fin d) (ZMod r) where
  toFun G := G * U
  invFun G := G * V
  left_inv G := by simp [Matrix.mul_assoc, h₁]
  right_inv G := by simp [Matrix.mul_assoc, h₂]

private def mulLeftEquiv
    (U V : Matrix (Fin d) (Fin d) (ZMod r)) (h₁ : U * V = 1) (h₂ : V * U = 1) :
    Matrix (Fin d) (Fin n) (ZMod r) ≃ Matrix (Fin d) (Fin n) (ZMod r) where
  toFun A := U * A
  invFun A := V * A
  left_inv A := by simp [← Matrix.mul_assoc, h₂]
  right_inv A := by simp [← Matrix.mul_assoc, h₁]

theorem leftKernelBasisLaw_bind_uniformRankMatrix (hd : k + n = d) :
    ((uniformRankMatrix r d n n).bind (leftKernelBasisLaw r k)) =
      uniformRankMatrix r k d k := by
  classical
  let As := Finset.univ.filter fun A : Matrix (Fin d) (Fin n) (ZMod r) => A.rank = n
  let Gs := Finset.univ.filter fun G : Matrix (Fin k) (Fin d) (ZMod r) => G.rank = k
  have hAs : As.Nonempty := by
    obtain ⟨A, hA⟩ := exists_rank_eq_height (r := r) (a := n) (b := d) (by omega)
    exact ⟨Aᵀ, by simpa [As, Matrix.rank_transpose] using hA⟩
  have hGs : Gs.Nonempty := by
    obtain ⟨G, hG⟩ := exists_rank_eq_height (r := r) (a := k) (b := d) (by omega)
    exact ⟨G, by simp [Gs, hG]⟩
  rw [uniformRankMatrix, dite_eq_left hAs, uniformRankMatrix, dite_eq_left hGs]
  let μ := (PMF.uniformOfFinset As hAs).bind (leftKernelBasisLaw r k)
  change μ = PMF.uniformOfFinset Gs hGs
  have hBasis (A : Matrix (Fin d) (Fin n) (ZMod r)) (hA : A.rank = n) :
      (Finset.univ.filter (fun G : Matrix (Fin k) (Fin d) (ZMod r) =>
        IsLeftKernelBasis G A)).Nonempty := by
    obtain ⟨G, hG⟩ := exists_leftKernelBasis A hA hd
    exact ⟨G, by simp [hG]⟩
  have hzero (G : Matrix (Fin k) (Fin d) (ZMod r)) (hG : G ∉ Gs) : μ G = 0 := by
    apply (PMF.apply_eq_zero_iff μ G).mpr
    intro h
    obtain ⟨A, hA, hGA⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    have hAn : A.rank = n := by
      simpa [As, PMF.mem_support_uniformOfFinset_iff] using hA
    rw [leftKernelBasisLaw, dite_eq_left (hBasis A hAn), PMF.mem_support_uniformOfFinset_iff,
      Finset.mem_filter] at hGA
    exact hG (by simp [Gs, ((isLeftKernelBasis_iff A hAn hd G).mp hGA.2).1])
  have heq (G H : Matrix (Fin k) (Fin d) (ZMod r)) (hG : G ∈ Gs) (hH : H ∈ Gs) :
      μ G = μ H := by
    have hGr : G.rank = k := by simpa [Gs] using hG
    have hHr : H.rank = k := by simpa [Gs] using hH
    obtain ⟨U, V, hUV, hVU, hGU⟩ := exists_mul_eq_of_rank_eq_height G H hGr hHr
    let eA := mulLeftEquiv V U hVU hUV (n := n)
    let eG := mulRightEquiv U V hUV hVU (k := k)
    have hAr (A : Matrix (Fin d) (Fin n) (ZMod r)) : (eA A).rank = A.rank :=
      rank_mul_eq_of_mul_eq_one_left A hUV
    have hGA (A : Matrix (Fin d) (Fin n) (ZMod r)) (hA : A.rank = n)
        (B : Matrix (Fin k) (Fin d) (ZMod r)) :
        IsLeftKernelBasis (eG B) (eA A) ↔ IsLeftKernelBasis B A := by
      rw [isLeftKernelBasis_iff _ ((hAr A).trans hA) hd,
        isLeftKernelBasis_iff A hA hd]
      change (B * U).rank = k ∧ (B * U) * (V * A) = 0 ↔ B.rank = k ∧ B * A = 0
      rw [rank_mul_eq_of_mul_eq_one_right B hUV, Matrix.mul_assoc B,
        ← Matrix.mul_assoc U, hUV, Matrix.one_mul]
    have hmass (A : Matrix (Fin d) (Fin n) (ZMod r)) (hA : A.rank = n) :
        leftKernelBasisLaw r k A G = leftKernelBasisLaw r k (eA A) H := by
      rw [leftKernelBasisLaw, dite_eq_left (hBasis A hA), leftKernelBasisLaw,
        dite_eq_left (hBasis _ ((hAr A).trans hA)), PMF.uniformOfFinset_apply, PMF.uniformOfFinset_apply]
      have hH' : eG G = H := hGU
      have hcard :
          (Finset.univ.filter fun B : Matrix (Fin k) (Fin d) (ZMod r) =>
            IsLeftKernelBasis B A).card =
          (Finset.univ.filter fun B : Matrix (Fin k) (Fin d) (ZMod r) =>
            IsLeftKernelBasis B (eA A)).card := by
        apply Finset.card_equiv eG
        intro B
        simp [hGA A hA B]
      simp [hcard, ← hH', hGA A hA G]
    change ((PMF.uniformOfFinset As hAs).bind (leftKernelBasisLaw r k)) G =
      ((PMF.uniformOfFinset As hAs).bind (leftKernelBasisLaw r k)) H
    simp only [PMF.bind_apply, tsum_fintype]
    rw [← eA.sum_comp (fun A => PMF.uniformOfFinset As hAs A * leftKernelBasisLaw r k A H)]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [PMF.uniformOfFinset_apply, PMF.uniformOfFinset_apply]
    by_cases hA : A.rank = n
    · simp [As, hA, hAr A, hmass A hA]
    · simp [As, hA, hAr A]
  obtain ⟨G, hG⟩ := hGs.exists_mem
  apply PMF.pmf_eq_uniformOfFinset_of_ite_const (c := μ G) hGs
  intro H
  by_cases hH : H ∈ Gs
  · simpa [hH] using heq H G hH hG
  · simpa [hH] using hzero H hH

end LevelledHE.Lib.Syndrome

end
