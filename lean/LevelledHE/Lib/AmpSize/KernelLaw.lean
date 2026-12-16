module

public import LevelledHE.Lib.AmpSize.Rejection
public import CslibFrontier.Probability.PMF.UniformImage

/-! Multiplying a fixed ordered left-kernel basis by a uniform invertible matrix. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Probability
open scoped Matrix ENNReal

private theorem linearIndependent_row_iff_rank_eq {F : Type} [Field F] {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) F) :
    LinearIndependent F M.row ↔ M.rank = a := by
  simpa only [Fintype.card_fin, Set.finrank, Matrix.finrank_span_range_row] using
    (linearIndependent_iff_card_eq_finrank_span (R := F) (b := M.row)).trans eq_comm

private theorem row_mul_eq_comp {F : Type} [Field F] {k d : ℕ}
    (M : Matrix (Fin k) (Fin k) F) (G : Matrix (Fin k) (Fin d) F) :
    (M * G).row = G.vecMulLinear ∘ M.row := rfl

theorem isLeftKernelBasis_mul_iff {r n d k : ℕ} [Fact r.Prime]
    {A : Matrix (Fin d) (Fin n) (ZMod r)} {G : Matrix (Fin k) (Fin d) (ZMod r)}
    (hG : IsLeftKernelBasis G A) (M : Matrix (Fin k) (Fin k) (ZMod r)) :
    IsLeftKernelBasis (M * G) A ↔ M.rank = k := by
  have hrow := row_mul_eq_comp M G
  change LinearIndependent (ZMod r) G.row ∧
    Submodule.span (ZMod r) (Set.range G.row) = leftKernel A at hG
  change (LinearIndependent (ZMod r) (M * G).row ∧
    Submodule.span (ZMod r) (Set.range (M * G).row) = leftKernel A) ↔ _
  rw [hrow, ← linearIndependent_row_iff_rank_eq]
  refine ⟨fun h => LinearIndependent.of_comp G.vecMulLinear h.1, fun h => ?_⟩
  have hinj : Function.Injective G.vecMulLinear := Matrix.vecMul_injective_iff.mpr hG.1
  have htop : Submodule.span (ZMod r) (Set.range M.row) = ⊤ :=
    h.span_eq_top_of_card_eq_finrank' (by simp)
  refine ⟨h.map' G.vecMulLinear (LinearMap.ker_eq_bot.mpr hinj), ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, htop, Submodule.map_top, range_vecMulLinear,
    hG.2]

theorem uniformRankMatrix_map_mul_eq_leftKernelBasisLaw {r n d k : ℕ} [Fact r.Prime]
    {A : Matrix (Fin d) (Fin n) (ZMod r)} {G : Matrix (Fin k) (Fin d) (ZMod r)}
    (hG : IsLeftKernelBasis G A) :
    (uniformRankMatrix r k k k).map (· * G) = leftKernelBasisLaw r k A := by
  classical
  let S := Finset.univ.filter (fun M : Matrix (Fin k) (Fin k) (ZMod r) => M.rank = k)
  let T := Finset.univ.filter (fun H : Matrix (Fin k) (Fin d) (ZMod r) => IsLeftKernelBasis H A)
  have hS : S.Nonempty := ⟨1, by simp [S]⟩
  have hT : T.Nonempty := ⟨G, by simp [T, hG]⟩
  have hGrange : LinearMap.range G.vecMulLinear = leftKernel A := by
    rw [range_vecMulLinear]
    exact hG.2
  have hGinjective : Function.Injective G.vecMulLinear := Matrix.vecMul_injective_iff.mpr hG.1
  have hinj : Function.Injective (fun M : Matrix (Fin k) (Fin k) (ZMod r) => M * G) := by
    intro M N h
    ext i j
    have hrow := congrArg (fun X : Matrix (Fin k) (Fin d) (ZMod r) => X.row i) h
    simp only [row_mul_eq_comp, Function.comp_apply] at hrow
    exact congrFun (hGinjective hrow) j
  have himage : S.image (· * G) = T := by
    ext H
    simp only [Finset.mem_image, S, T, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨M, hM, rfl⟩
      exact (isLeftKernelBasis_mul_iff hG M).mpr hM
    · intro hH
      have hrow (i : Fin k) : ∃ w : Fin k → ZMod r, G.vecMulLinear w = H.row i := by
        apply LinearMap.mem_range.mp
        rw [hGrange, ← hH.2]
        exact Submodule.subset_span ⟨i, rfl⟩
      choose f hf using hrow
      let M := Matrix.of f
      have hM : M * G = H := by
        ext i j
        exact congrFun (hf i) j
      exact ⟨M, (isLeftKernelBasis_mul_iff hG M).mp (hM.symm ▸ hH), hM⟩
  rw [uniformRankMatrix, leftKernelBasisLaw, dite_eq_left hS, dite_eq_left hT,
    PMF.map_uniformOfFinset_of_injOn S hS hinj.injOn]
  ext H
  simp only [PMF.uniformOfFinset_apply, himage, T]

/-- Draw the change-of-basis matrix by capped rejection, then multiply by the chosen basis. -/
noncomputable def cappedKernelBasis (r n k : ℕ) {d : ℕ}
    (G : Matrix (Fin k) (Fin d) (ZMod r)) : ProbComp (Matrix (Fin k) (Fin d) (ZMod r)) :=
  (· * G) <$> cappedRankMatrix r k k (4 * n) (4 * n)

theorem closeTo_cappedKernelBasis {r n k d c : ℕ} [Fact r.Prime] (hr : 3 ≤ r)
    (hn : 16 ≤ n) (hk : k ≤ 3 * n + 1)
    {A : Matrix (Fin d) (Fin c) (ZMod r)} {G : Matrix (Fin k) (Fin d) (ZMod r)}
    (hG : IsLeftKernelBasis G A) :
    CloseTo (cappedKernelBasis r n k G).eval (leftKernelBasisLaw r k A)
      (ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹) := by
  have h := (closeTo_cappedRankMatrix r n k k hr hn le_rfl hk).map (· * G)
  rw [uniformRankMatrix_map_mul_eq_leftKernelBasisLaw hG] at h
  simpa only [cappedKernelBasis, ProbComp.eval_map] using h

end LevelledHE.Lib.AmpSize

end
