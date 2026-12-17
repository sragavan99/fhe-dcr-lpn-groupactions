module

public import LevelledHE.Statements.lem_se_residue_poly
public import LevelledHE.Proofs.lem_se_admissible
public import LevelledHE.Lib.SEPairs.Parameters
public import LevelledHE.Lib.SEPairs.Residue

@[expose] public section

namespace LevelledHE

open Lib.SEPairs

theorem lem_se_residue_poly : Statements.lem_se_residue_poly := by
  intro lam tests
  dsimp only
  have ha := ((lem_se_admissible lam (lam_pos_of_tests tests)).2.2 tests).1
  change ((SE.params lam).toTransitionParams).Admissible at ha
  generalize (SE.params lam).toTransitionParams = π at ha ⊢
  intro N _ c _ P _ r hr j _
  have hrpos : 0 < r := (ha.oddPrime_R r hr).1.pos
  let : NeZero r := ⟨hrpos.ne'⟩
  let weights := SE.checksumWeights π N c P
  let Y := SE.liftedRead r weights
  have heval (coins : SE.ReadCoins π r) (z : SE.Var π → Bool) :
      boolEval z (Y coins) = SE.liftedValue r weights coins z ∧
        boolEval z (Y coins) ≡ (SE.checksum π N c P z : ℤ) [ZMOD (r : ℤ)] := by
    refine ⟨boolEval_liftedRead r weights coins z, ?_⟩
    rw [boolEval_liftedRead]
    exact liftedValue_modEq_checksum N c P r coins z
  have hres (coins : SE.ReadCoins π r) (z : SE.Var π → Bool)
      (hz : |boolEval z (Y coins)| ≤ (π.W r : ℤ)) :
      boolEval z (SE.residuePoly π r j (Y coins)) =
        if boolEval z (Y coins) ≡ (j : ℤ) [ZMOD (r : ℤ)] then 1 else 0 := by
    rw [SE.residuePoly, Sanity.Transition.boolEval_multilinearOf_eq]
    exact Lib.Reads.residueValue_eq_indicator_of_abs_le hz
  refine ⟨fun i u _ => Lib.Reads.liftCoeff_pair_and_modEq r (weights i.succ % r) u,
    fun i => Lib.Reads.sum_liftCoeff_eq_zero (Nat.mod_lt _ hrpos).le, heval, ?_, ?_⟩
  · intro coins
    exact ⟨totalDegree_se_residuePoly_le r j _ (totalDegree_liftedRead_le r weights coins),
      hres coins⟩
  · intro x _ coins h
    rw [hres coins (SE.truePoint x) h]
    exact if_congr ⟨fun hm => (heval coins (SE.truePoint x)).2.symm.trans hm,
      fun hm => (heval coins (SE.truePoint x)).2.trans hm⟩ rfl rfl

end LevelledHE

end
