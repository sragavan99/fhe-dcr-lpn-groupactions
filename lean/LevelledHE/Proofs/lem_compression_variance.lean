module

public import LevelledHE.Statements.lem_compression_variance
public import LevelledHE.Lib.Syndrome.Compression
import CslibFrontier.Probability.PMF.UniformBridge

/-! Proof of mean preservation and variance contraction for matrix compression. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability
open LevelledHE.Lib.Syndrome
open scoped BigOperators

private theorem ofReal_expect {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((𝔼 i ∈ s, f i : ℝ) : ℂ) = 𝔼 i ∈ s, (f i : ℂ) := by
  simp [Finset.expect_eq_sum_div_card]

theorem lem_compression_variance : Statements.lem_compression_variance := by
  intro r _ d k k' _ hkk' F _
  classical
  let Fbar : Matrix (Fin k') (Fin d) (ZMod r) → ℝ := fun G =>
    ∑ M : Matrix (Fin k) (Fin k') (ZMod r), (uniformRankMatrix r k k' k M).toReal * F (M * G)
  change (𝔼 G, Fbar G) = (𝔼 X, F X) ∧
    (𝔼 G, (Fbar G - 𝔼 G', Fbar G') ^ 2) ≤
      (r : ℝ) ^ (-((k' : ℤ) - k)) * 𝔼 X, (F X - 𝔼 X', F X') ^ 2
  have hne := fullRowRankSet_nonempty (r := r) hkk'
  have hF (G : Matrix (Fin k') (Fin d) (ZMod r)) :
      Fbar G = 𝔼 M ∈ fullRowRankSet r k k', F (M * G) := by
    unfold Fbar
    rw [uniformRankMatrix]
    simp only [fullRowRankSet] at hne ⊢
    rw [dite_eq_left hne]
    exact PMF.sum_uniformOfFinset_toReal_mul _ hne _
  have hFcomplex (G : Matrix (Fin k') (Fin d) (ZMod r)) :
      compressComplex (fun X => (F X : ℂ)) G = (Fbar G : ℂ) := by
    rw [compressComplex, hF, ofReal_expect]
  have hmeanComplex := compressComplex_expect (d := d) hkk' (fun X => (F X : ℂ))
  simp_rw [hFcomplex, ← ofReal_expect] at hmeanComplex
  have hmean := Complex.ofReal_injective hmeanComplex
  refine ⟨hmean, ?_⟩
  let f : Matrix (Fin k) (Fin d) (ZMod r) → ℂ := fun X => ((F X - (𝔼 X', F X') : ℝ) : ℂ)
  have hf : (𝔼 X, f X) = 0 := by
    simp only [f]
    rw [← ofReal_expect, Finset.expect_sub_distrib, Fintype.expect_const, sub_self, Complex.ofReal_zero]
  have hcenter (G : Matrix (Fin k') (Fin d) (ZMod r)) :
      compressComplex f G = ((Fbar G - (𝔼 X', F X') : ℝ) : ℂ) := by
    simp only [compressComplex, f]
    rw [← ofReal_expect, Finset.expect_sub_distrib, Finset.expect_const hne, hF]
  have hvar := compressComplex_energy_le (b := k') hkk' f hf
  simp_rw [hcenter, f, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hvar
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : r.Prime).ne_zero
  rw [hmean, neg_sub, zpow_sub₀ hr, zpow_natCast, zpow_natCast]
  exact hvar

end LevelledHE

end
