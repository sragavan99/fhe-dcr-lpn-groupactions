module

public import LevelledHE.Statements.lem_residue_poly
public import LevelledHE.Proofs.lem_masked_read
public import LevelledHE.Lib.Reads.LiftedRead
public import LevelledHE.Lib.Reads.Newton

/-! Lifted reads, Newton interpolation and evaluation at the true point. -/

@[expose] public section

namespace LevelledHE

open Lib.Reads
open scoped Matrix

theorem lem_residue_poly : Statements.lem_residue_poly := by
  intro π hπ key hkey r hr ω s _hs x
  have hprime := (hπ.oddPrime_R r hr).1
  let : NeZero r := ⟨hprime.ne_zero⟩
  have hread (u : ReadCoins π r) :
      boolEval (truePoint key.mask) (liftedRead key.pub r ω u) ≡
        ((ω ⬝ᵥ x).val : ℤ) [ZMOD (r : ℤ)] :=
    boolEval_liftedRead_truePoint_modEq lem_masked_read key hkey hr hprime ω u
  have hwindow (u : ReadCoins π r) (z : Var π → Bool)
      (hz : |boolEval z (liftedRead key.pub r ω u)| ≤ (π.W r : ℤ)) :
      boolEval z (residuePoly π r s (liftedRead key.pub r ω u)) =
        if boolEval z (liftedRead key.pub r ω u) ≡ (s : ℤ) [ZMOD (r : ℤ)] then 1 else 0 := by
    rw [Sanity.Transition.boolEval_residuePoly]
    exact residueValue_eq_indicator_of_abs_le hz
  refine ⟨fun v h u _ => liftCoeff_pair_and_modEq r (kappa key.pub r ω v h) u,
    fun v h => sum_liftCoeff_eq_zero (ZMod.val_lt _).le, hread,
    fun u => ⟨⟨totalDegree_residuePoly_le r s _ (totalDegree_liftedRead_le key.pub r ω u),
      fun _ hv => field_of_mem_vars_liftedRead key.pub r ω u (vars_residuePoly_subset r s _ hv)⟩,
      hwindow u⟩, ?_⟩
  intro u hu
  rw [hwindow u _ hu]
  have hmod :
      boolEval (truePoint key.mask) (liftedRead key.pub r ω u) ≡ (s : ℤ) [ZMOD (r : ℤ)] ↔
        ((ω ⬝ᵥ x).val : ℤ) ≡ (s : ℤ) [ZMOD (r : ℤ)] :=
    ⟨(hread u).symm.trans, (hread u).trans⟩
  simp only [hmod, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]

end LevelledHE

end
