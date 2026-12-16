module

public import LevelledHE.Statements.lem_batch_reuse
import LevelledHE.Lib.Tails.BatchCounting
import LevelledHE.Lib.Tails.BatchLaw
import LevelledHE.Lib.Tails.Noise
import LevelledHE.Proofs.lem_chernoff

/-! Proof of `lem_batch_reuse`. -/

@[expose] public section

namespace LevelledHE

open Lib.Tails

theorem lem_batch_reuse : Statements.lem_batch_reuse := by
  intro r _ τ hτ₀ hτ₁ d hd m hm
  refine ⟨?_, replacement_batch_tail lem_chernoff r hτ₀ hτ₁ d m hd hm⟩
  intro e he f₀
  have hfcard : hammingNorm f₀ ≤ d := by simpa only [Fintype.card_fin] using
    (hammingNorm_le_card_fintype (x := f₀))
  have hecard : hammingNorm e ≤ m := by simpa only [Fintype.card_fin] using
    (hammingNorm_le_card_fintype (x := e))
  obtain ⟨hdm, hpattern⟩ := matching_probability_lower_bound (tauBar_pos_of_prime r hτ₀)
    ((tauBar_le_rate r hτ₀.le).trans hτ₁) hd hfcard hecard hm he
  have hmass := reusedWord_mass_ge_matching hdm e f₀
  rw [card_matching_embeddings, Nat.cast_mul] at hmass
  have hτ₁' : τ ≤ 1 := by linarith only [hτ₁]
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (Fact.out : r.Prime).one_lt.le
  have hnonneg : 0 ≤ (1 / ((r : ℝ) - 1)) ^ hammingNorm f₀ :=
    pow_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr hr')) _
  rw [replacementNoiseVec_apply_toReal hτ₀.le hτ₁', ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hpattern hnonneg).trans hmass

end LevelledHE

end
