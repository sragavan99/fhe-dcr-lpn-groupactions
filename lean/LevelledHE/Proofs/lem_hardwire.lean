module

public import LevelledHE.Statements.lem_hardwire
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Data.Finset.Max

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability
open scoped BigOperators

theorem lem_hardwire : Statements.lem_hardwire := by
  intro Z W W' _ p q q' A g g'
  classical
  dsimp only
  let accept := fun (law : PMF (List Bool)) => ((distinguishingGame law A).succProbability : ℝ)
  let gap := fun z => accept (q.map (g z)) - accept (q'.map (g' z))
  have havg (k : Z → PMF (List Bool)) :
      accept (p.bind k) = ∑ z, (p z).toReal * accept (k z) := by
    simp only [accept, Game.coe_succProbability, distinguishingGame_eq_bind,
      PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_apply_toReal]
  change |accept (p.bind fun z => q.map (g z)) - accept (p.bind fun z => q'.map (g' z))| =
    |∑ z, (p z).toReal * gap z| ∧
    ∃ z₀ ∈ p.support, (∀ z ∈ p.support, |gap z| ≤ |gap z₀|) ∧
      |∑ z, (p z).toReal * gap z| ≤ |gap z₀|
  constructor
  · rw [havg, havg]
    simp only [gap, mul_sub, Finset.sum_sub_distrib]
  · let supported := Finset.univ.filter fun z => z ∈ p.support
    obtain ⟨z, hz⟩ := p.support_nonempty
    have hne : supported.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
    obtain ⟨z₀, hz₀, hmax⟩ := supported.exists_max_image (fun z => |gap z|) hne
    have hbound : ∀ z ∈ p.support, |gap z| ≤ |gap z₀| := fun z hz =>
      hmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    exact ⟨z₀, (Finset.mem_filter.mp hz₀).2, hbound, PMF.abs_sum_toReal_mul_le_of_support p hbound⟩

end LevelledHE

end
