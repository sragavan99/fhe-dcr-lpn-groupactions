module

public import LevelledHE.Statements.lem_syndrome
public import LevelledHE.Lib.Syndrome.KernelLaw
import LevelledHE.Sanity.Prefix
import LevelledHE.Sanity.Amplifier
import CslibFrontier.Probability.StatisticalDistance.Filter
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Event

/-! Proof of the syndrome form and the finite-field rank bounds. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability
open scoped ENNReal Matrix
open LevelledHE.Lib.Syndrome

private theorem rank_failure_le {r : ℕ} [Fact r.Prime] (a b : ℕ) :
    Pr[PMF.uniformOfFintype (Matrix (Fin a) (Fin b) (ZMod r)), {A | A.rank < a}] ≤
      (r : ℝ) ^ ((a : ℤ) - b) / ((r : ℝ) - 1) := by
  have hevent :
      {A : Matrix (Fin a) (Fin b) (ZMod r) | A.rank < a} =
      {A | ¬ LinearIndependent (ZMod r) A.row} := by
    ext A
    simp only [Set.mem_ofPred_eq, row_independent_iff_rank]
    exact lt_iff_le_and_ne.trans (and_iff_right A.rank_le_height)
  rw [hevent]
  exact dependent_rows_le a b

theorem lem_syndrome : Statements.lem_syndrome := by
  intro r _ n _
  classical
  have hr : (1 : ℝ) < r := by exact_mod_cast (Fact.out : r.Prime).one_lt
  have hden : (1 : ℝ) ≤ (r : ℝ) - 1 := by
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (Fact.out : r.Prime).two_le
    linarith
  refine ⟨?_, ⟨leftKernelBasisLaw_bind_uniformRankMatrix (by omega), ?_⟩, ?_, fun k k' _ _ => dependent_rows_le k k'⟩
  · let e := (Matrix.transposeAddEquiv (Fin (4 * n + 1)) (Fin n) (ZMod r)).toEquiv
    have hmap := PMF.uniformOfFintype_map_equiv e
    have hevent :
        e ⁻¹' {A : Matrix (Fin n) (Fin (4 * n + 1)) (ZMod r) | A.rank < n} =
          {A : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r) | A.rank < n} := by
      ext A
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have heA : e A = Aᵀ := rfl
      rw [heA]
      rw [Matrix.rank_transpose]
    rw [← hevent, ← PMF.toOuterMeasure_map_apply, hmap]
    refine (rank_failure_le (r := r) n (4 * n + 1)).trans ?_
    have hexp : (n : ℤ) - ↑(4 * n + 1) ≤ -(3 * (n : ℤ)) := by push_cast; omega
    exact (div_le_self (by positivity) hden).trans (zpow_le_zpow_right₀ hr.le hexp)
  · intro s f A _ G hG
    exact Sanity.Amplifier.mulVec_add_of_mul_eq_zero
      (Sanity.Amplifier.mul_eq_zero_of_mem_leftKernelBasisLaw A hG) s f
  · intro k hk
    let p := PMF.uniformOfFintype (Matrix (Fin k) (Fin (4 * n + 1)) (ZMod r))
    let S : Set (Matrix (Fin k) (Fin (4 * n + 1)) (ZMod r)) := {A | A.rank = k}
    have hs : ∃ A ∈ S, A ∈ p.support := by
      obtain ⟨A, hA⟩ := exists_rank_eq_height (r := r) hk
      exact ⟨A, hA, PMF.mem_support_uniformOfFintype A⟩
    have hcompl : Sᶜ = {A | A.rank < k} := by
      ext A
      change A.rank ≠ k ↔ A.rank < k
      exact (lt_iff_le_and_ne.trans (and_iff_right A.rank_le_height)).symm
    rw [Sanity.Prefix.uniformRankMatrix_eq_filter r k (4 * n + 1) k hs]
    apply CloseTo.symm
    apply closeTo_self_filter_of_le p S hs
    rw [hcompl]
    have hprob := rank_failure_le (r := r) k (4 * n + 1)
    push_cast at hprob
    rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top p _)]
    exact ENNReal.ofReal_le_ofReal hprob

end LevelledHE

end
