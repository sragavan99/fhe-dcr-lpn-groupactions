module

public import LevelledHE.Lib.SEPairs.Polynomial
public import LevelledHE.Lib.Reads.LiftedRead
public import LevelledHE.Lib.Reads.Newton

@[expose] public section

namespace LevelledHE.Lib.SEPairs

open MvPolynomial
open scoped BigOperators

theorem boolEval_liftedRead {π : SE.TransitionParams} (r : ℕ)
    (weights : Fin (π.ell + 1) → ℕ) (coins : SE.ReadCoins π r) (z : SE.Var π → Bool) :
    boolEval z (SE.liftedRead r weights coins) = SE.liftedValue r weights coins z := by
  simp only [boolEval, SE.liftedRead, SE.liftedValue, map_add, map_sum, map_mul, eval_C, eval_X,
    mul_ite, mul_one, mul_zero]

/-- The affine degree argument of Part I's `Lib.Reads.totalDegree_liftedRead_le`, with one
coefficient per exponent bit. -/
theorem totalDegree_liftedRead_le {π : SE.TransitionParams} (r : ℕ)
    (weights : Fin (π.ell + 1) → ℕ) (coins : SE.ReadCoins π r) :
    (SE.liftedRead r weights coins).totalDegree ≤ 1 := by
  unfold SE.liftedRead
  refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; exact Nat.zero_le _) ?_)
  exact totalDegree_finsetSum_le fun _ _ =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])

/-- The Part I parameter type specialized to a single binary field, with one indicator per
short-exponent bit. Only its variable type and half-width are used in the Newton proof. -/
private def binaryField (π : SE.TransitionParams) : LevelledHE.TransitionParams where
  t := π.t
  Kstar := π.Kstar
  T := π.T
  w := fun _ => π.ell
  P := π.P
  R := {2}
  d := fun _ => π.ell
  W := π.W

private def binaryFieldEquiv (π : SE.TransitionParams) : SE.Var π ≃ LevelledHE.Var (binaryField π) where
  toFun i :=
    ⟨(2, i.val, 1), LevelledHE.TransitionParams.mem_varSet.mpr
      ⟨Finset.mem_singleton_self 2, i.isLt, Nat.zero_lt_succ 0, Nat.lt_succ_self 1⟩⟩
  invFun v := ⟨v.val.2.1, (LevelledHE.TransitionParams.mem_varSet.mp v.property).2.1⟩
  left_inv _ := rfl
  right_inv v := by
    have hv := LevelledHE.TransitionParams.mem_varSet.mp v.property
    have hr : v.val.1 = 2 := Finset.mem_singleton.mp hv.1
    have ha : v.val.2.2 = 1 := by omega
    apply Subtype.ext
    exact Prod.ext hr.symm (Prod.ext rfl ha.symm)

private theorem boolEval_rename' {σ τ : Type*} (f : σ → τ) (z : τ → Bool)
    (Y : MvPolynomial σ ℤ) : boolEval z (rename f Y) = boolEval (z ∘ f) Y := by
  rw [boolEval, eval_rename, boolEval]
  rfl

/-- Transport Part I's Newton interpolation degree bound to the short-exponent variables
by using the single binary field as a renaming of those variables. -/
theorem totalDegree_se_residuePoly_le {π : SE.TransitionParams} (r j : ℕ)
    (Y : MvPolynomial (SE.Var π) ℤ) (hY : Y.totalDegree ≤ 1) :
    (SE.residuePoly π r j Y).totalDegree ≤ 2 * π.W r := by
  let e := binaryFieldEquiv π
  let Z := rename e Y
  let P := LevelledHE.residuePoly (binaryField π) r j Z
  have hp : P.totalDegree ≤ 2 * π.W r :=
    Reads.totalDegree_residuePoly_le r j Z ((totalDegree_rename_le _ _).trans hY)
  have h (z : SE.Var π → Bool) :
      boolEval z (rename e.symm P) = residueValue r j (π.W r) (boolEval z Y) := by
    rw [boolEval_rename']
    change boolEval (z ∘ e.symm)
      (multilinearOf fun u => residueValue r j (π.W r) (boolEval u Z)) = _
    rw [Sanity.Transition.boolEval_multilinearOf_eq]
    dsimp only [Z]
    rw [boolEval_rename', show (z ∘ ⇑e.symm) ∘ ⇑e = z from
      funext fun i => congrArg z (e.symm_apply_apply i)]
  unfold SE.residuePoly
  simp_rw [← h]
  exact (totalDegree_multilinearOf_eval_le _).trans ((totalDegree_rename_le _ _).trans hp)

theorem liftedValue_modEq_checksum {π : SE.TransitionParams} (N : ℕ) (c : SE.Pair)
    (P r : ℕ) [NeZero r] (coins : SE.ReadCoins π r) (z : SE.Var π → Bool) :
    SE.liftedValue r (SE.checksumWeights π N c P) coins z ≡
      (SE.checksum π N c P z : ℤ) [ZMOD (r : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [SE.liftedValue, SE.checksum, Int.cast_add, Nat.cast_add, Int.cast_natCast,
    ZMod.coe_valMinAbs, Int.cast_sum, Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : z i
  · simp only [hi, ite_true]
    have hc := (ZMod.intCast_eq_intCast_iff _ _ r).mpr
      (Reads.liftCoeff_pair_and_modEq r (SE.checksumWeights π N c P i.succ % r) (coins i)).2
    simpa only [Int.cast_natCast, ZMod.natCast_mod] using hc
  · simp [hi]

end LevelledHE.Lib.SEPairs

end
