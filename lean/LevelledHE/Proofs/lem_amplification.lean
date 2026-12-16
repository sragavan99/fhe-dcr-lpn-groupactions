module

public import LevelledHE.Statements.lem_amplification
public import LevelledHE.Lib.Amplification.TopUp
public import LevelledHE.Lib.Amplification.Planted
public import LevelledHE.Proofs.lem_amplifier_size
public import LevelledHE.Proofs.lem_batch_reuse
public import LevelledHE.Proofs.lem_column_test
public import LevelledHE.Proofs.lem_hoeffding
public import LevelledHE.Proofs.lem_support_test
public import LevelledHE.Proofs.lem_syndrome
public import LevelledHE.Proofs.lem_validation

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability
open LevelledHE.Sanity.Amplifier LevelledHE.Lib.Amplification

theorem lem_amplification : Statements.lem_amplification := by
  apply lem_amplification_iff_spec.mpr
  intro 𝒜
  obtain ⟨π₀, ℬ, advice, hℬ⟩ := lem_amplifier_size_size_clauses lem_amplifier_size 𝒜
  refine ⟨π₀, ℬ, advice,
    fun r _ hr2 n hn hrn τη τ h0 h1 h2 hτbar γ hγ hγ1 hexp k a S hgap hk hS => ?_⟩
  obtain ⟨Sℬ, hbound, hsize, hclose⟩ :=
    hℬ r hr2 n hn hrn τη τ h0 h1 h2 hτbar γ hγ hγ1 hexp k a S hgap hk hS
  refine ⟨Sℬ, hbound, hsize, hclose, implemented_advantage_of_ideal hsize hclose ?_⟩
  have hreal := planted_noTopUp_acceptance lem_batch_reuse lem_column_test lem_hoeffding
    lem_support_test lem_syndrome hr2 hn (h0.trans h1) h2 hτbar hγ hγ1 hexp _ hgap
  have hr3 : 3 ≤ r := by
    have := (Fact.out : Nat.Prime r).two_le
    omega
  have h₁ := (amplification_hyps_imp_size_hyps hn hrn h2).1
  have hrandom := idealRandomGame_succProbability_le lem_validation hr3 (by omega) h₁ τη τ γ
    (𝒜.prefixTest k a r (2 * n + 1) (4 * n + 1))
  rw [idealRealGame_eq_noTopUp r n h0 h1 (by linarith only [h2])]
  simp only [ampDelta, zero_mul, mul_zero, add_zero]
  linarith only [hreal, hrandom]

end LevelledHE

end
