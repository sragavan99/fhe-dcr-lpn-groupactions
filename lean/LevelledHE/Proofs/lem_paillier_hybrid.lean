module

public import LevelledHE.Statements.lem_paillier_hybrid
public import LevelledHE.Lib.Reductions.Paillier

/-! Proof of the Paillier hybrid by shifting the DCR input by the simulated plaintext. -/

@[expose] public section

namespace LevelledHE

open Cslib.Crypto Filter Lib.Reductions

theorem lem_paillier_hybrid : Statements.lem_paillier_hybrid := by
  intro εD α θ δ' hε hdcr hθε Sim hSim simAdvice hsimAdvice A hA advice hadvice
  obtain ⟨D, htime, hgames⟩ := exists_paillierReduction hSim hA
  obtain ⟨t₀, hD⟩ := hdcr D
  have ht := tendsto_paillier_t α θ δ' (Sanity.Hybrids.theta_pos hε hθε)
  have hsize := eventually_paillier_sizeAtMostOn (α := α) (δ' := δ') hε hθε D htime
    hsimAdvice hadvice
  refine eventually_atTop.mp ?_
  filter_upwards [ht.eventually_ge_atTop t₀, ht.eventually_ge_atTop 3, hsize]
    with lam hlarge ht3 hs
  rw [← hgames lam ((params α θ δ' lam).t) (simAdvice lam) (advice lam)]
  exact hD _ hlarge ht3 _ hs

end LevelledHE

end
