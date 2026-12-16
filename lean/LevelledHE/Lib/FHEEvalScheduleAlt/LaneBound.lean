module

public import LevelledHE.Defs.Closed
import LevelledHE.Sanity.Samplers
import LevelledHE.Lib.Lanes.LaneBounds
import CslibFrontier.Foundations.Data.List.GetD

/-! The lane's output residue bound only depends on the moduli of the public data. -/

@[expose] public section

namespace LevelledHE.Lib.FHEEvalScheduleAlt

open Cslib Cslib.Probability

/-- Even for arbitrary operands and public data, each supported lane output is below the square
of the positive target modulus. -/
theorem closedLane_lt_target (S : LevelledSetup) (lam : ℕ)
    (pub : TransitionPublic (S.tp lam)) (hN : 0 < pub.N') (ty : NodeType)
    (operands : List (List ℕ)) {c : ℕ}
    (hc : c ∈ (ProbComp.eval (S.closedLane lam pub ty operands).run).support) :
    c < pub.N' ^ 2 := by
  rw [Sanity.Samplers.support_run] at hc
  simp only [LevelledSetup.closedLane, LevelledSetup.closedLaneWithSelections, laneRun,
    OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc
  obtain ⟨selected, _, inputs, _, coins, _, rfl⟩ := hc
  obtain ⟨h, hh⟩ := Nat.exists_eq_succ_of_ne_zero (Lib.Lanes.gamma_pos S.alpha S.theta S.delta' lam).ne'
  let C := S.closedLaneCircuit lam pub.N ty selected
  change (S.prm lam).Gamma = h + 1 at hh
  change (runSlots (fun _ => pub) C inputs coins (S.prm lam).Gamma).getD 0 0 < _
  rw [hh, runSlots]
  cases C.layers.getD h [] with
  | nil => simpa using Nat.pow_pos (n := 2) hN
  | cons gate rest =>
    let : NeZero (pub.N' ^ 2) := ⟨(Nat.pow_pos hN).ne'⟩
    simp only [List.mapIdx_cons, List.getD_cons_zero]
    exact ZMod.val_lt _

/-- A parsed self-transition returns residues below the square of its source modulus. -/
theorem closedLane_data_lt (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (hN : 0 < d.N) (hEq : d.N' = d.N) (ty : NodeType) (operands : List (List ℕ)) {c : ℕ}
    (hc : c ∈ (ProbComp.eval (S.closedLane lam (d.toPublic (S.tp lam)) ty operands).run).support) :
    c < d.N ^ 2 := by
  have htarget : 0 < (d.toPublic (S.tp lam)).N' := by
    change 0 < d.N'
    rwa [hEq]
  have hc' := closedLane_lt_target S lam (d.toPublic (S.tp lam)) htarget ty operands hc
  change c < d.N' ^ 2 at hc'
  rwa [hEq] at hc'

end LevelledHE.Lib.FHEEvalScheduleAlt

end
