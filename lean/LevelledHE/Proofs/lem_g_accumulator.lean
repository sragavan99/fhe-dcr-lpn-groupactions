module

public import LevelledHE.Statements.lem_g_accumulator
public import LevelledHE.Lib.GTransition.Turns
public import LevelledHE.Lib.GTransition.Circuit

@[expose] public section

namespace LevelledHE

open LevelledHE.G Cslib.Quantum P2 Lib.GTransition
open scoped BigOperators

theorem lem_g_accumulator : Statements.lem_g_accumulator := by
  intro b D J m fusions hJ _ a bits coefficients terms labels _
  dsimp only
  let phases := fun i : Fin fusions => groupTurns (labels i * (a + (bitNat (bits (terms i)) : D.Group)))
  have invariant {n : ℕ} (wire : Fin n) (law : PMF (List Bool × D.Group × Density (QWord n)))
      (support : ∀ result ∈ law.support,
        result.1.length = fusions ∧
        result.2.1 = ∑ i : Fin fusions, fusionSign (result.1[i.val]?.getD false) (labels i) ∧
        WireHasPhase wire (∑ i : Fin fusions, fusionSign (result.1[i.val]?.getD false) (phases i)) result.2.2) :
      ∀ result ∈ law.support,
        let sums := phaseRunningSum terms labels result.1
        result.1.length = fusions ∧ result.2.1 = ∑ k : Fin m, sums k ∧
          ∃ (φ : ℝ) (period : ℤ), WireHasPhase wire φ result.2.2 ∧
            φ = groupTurns (result.2.1 * a) +
              (∑ k : Fin m, groupTurns ((bitNat (bits k) : D.Group) * sums k)) + period ∧
            ((∀ k, if coefficients k = 0 then sums k = 0 else phaseFilter J (sums k) (coefficients k)) →
              ∃ (ζ : ℝ) (winding : ℤ), |ζ| ≤ (m : ℝ) * phaseFilterWidth J D.order ∧
                φ = groupTurns (result.2.1 * a) + phaseTarget coefficients bits + ζ + winding) := by
    intro result hr
    dsimp only
    obtain ⟨hLength, hHeader, hPhase⟩ := support result hr
    refine ⟨hLength, hHeader.trans (sum_phaseRunningSum terms labels result.1).symm, ?_⟩
    obtain ⟨period, hPeriod⟩ := phase_sum_decompose a bits terms labels result.1
    rw [← hHeader] at hPeriod
    refine ⟨_, period, hPhase, hPeriod, ?_⟩
    intro complete
    obtain ⟨ζ, turns, hζ, hTurns⟩ := phase_completed hJ coefficients bits _ complete
    refine ⟨ζ, turns + period, hζ, ?_⟩
    rw [hPeriod, hTurns, Int.cast_add]
    ring
  refine ⟨invariant _ _ (fusionProgram_support D.toGroupAction labels phases), ?_, ?_⟩
  · intro n wires outside
    exact invariant _ _ (placedFusion_support D.toGroupAction wires outside labels phases)
  · intro n wires outside φ ψ h₀ ξ
    exact placedFusion_runExact D wires outside φ ψ h₀ ξ _

end LevelledHE

end
