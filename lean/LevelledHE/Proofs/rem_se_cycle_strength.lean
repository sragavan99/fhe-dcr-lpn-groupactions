module

public import LevelledHE.Statements.rem_se_cycle_strength
import LevelledHE.Lib.SECycle.TablePrefix
import LevelledHE.Lib.SECycle.Marked
import LevelledHE.Lib.SECycle.ShiftLaw
import LevelledHE.Lib.SECycle.Sampling
import LevelledHE.Lib.SEPairsAlt.CycleScale
import LevelledHE.Proofs.lem_se_admissible

@[expose] public section

namespace LevelledHE

open Lib.SECycle Lib.SEPairsAlt

/-- The table-free scale and the degree-one projection from the key-cycle game. -/
theorem rem_se_cycle_strength : Statements.rem_se_cycle_strength := by
  refine ⟨cycle_v_le_ell_rpow, cycle_polynomial_scale, ?_, ?_, ?_⟩
  · intro ε hε hε'
    exact ⟨cycle_marked_size hε, negligible_markedDDH_error hε hε'⟩
  · intro P ε hε hε' hDDH
    exact tableFreeDDH_of_markedDDH P hε hε' hDDH
  · intro P h
    refine ⟨keyCycleCpaSecurity_of_keyCycleAssumption P h, ?_⟩
    have hd (lam : ℕ) (ht : SE.SetupTests lam) : 1 ≤ (SE.params lam).d :=
      ((lem_se_admissible lam (lam_pos_of_tests ht)).2.2 ht).1.d_pos
    refine keyCycleGameWith_truncate_security P (fun _ => 1) (fun lam => (SE.params lam).d)
      (fun lam hp => hd lam hp.1) ?_ h
    intro lam ht
    let p := SE.params lam
    have hprefix := dictionaryList_degree_prefix p.toTransitionParams (hd lam ht)
    have hJ := hprefix.length_le
    simp only [length_dictionaryList] at hJ
    have hfull : { p.toTransitionParams with d := p.d } = p.toTransitionParams := by
      unfold SE.SchemeParams.toTransitionParams
      rfl
    rw [hfull] at hJ
    exact hJ

end LevelledHE

end
