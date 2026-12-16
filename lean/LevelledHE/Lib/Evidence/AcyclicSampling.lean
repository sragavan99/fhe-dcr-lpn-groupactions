module

public import LevelledHE.Defs.Amend.Acyclic
public import LevelledHE.Lib.FHE.CycleSampling
import LevelledHE.Lib.Security.MaskDraw
import LevelledHE.Lib.Efficiency.SamplerMachine
import LevelledHE.Sanity.Amend.Acyclic

@[expose] public section

namespace LevelledHE.Lib.Evidence

open Cslib Cslib.Crypto Cslib.Probability
open Lib.Security (exactEval_bind exactEval_pure exactEval_map)
open Lib.Efficiency (drawRun_bind drawRun_pure)
open scoped ENNReal

/-- Project a closed key to the public word with one modulus and no monomial encryptions. -/
noncomputable def acyclicPublicPart (π : TransitionParams) (pk : PublicKey)
    (evk : ClosedEvaluationKey) : List Bool :=
  match pk, evk with
  | _, .key d => encAcyclicPublicKey π d
  | .modulus N, _ => writeBits (4 * π.t) N
  | .empty, _ => []

/-- Erasing the monomials preserves the full law of the remaining keys under capped draws. -/
theorem acyclicKeyGen_eq_project (S : LevelledSetup) (lam : ℕ) :
    (S.acyclicKeyGen lam).run.eval = (S.closedKeyGen lam).run.eval.map (fun keys =>
      ((keys.pk, acyclicPublicPart (S.tp lam) keys.pk keys.evk), keys.sk)) := by
  classical
  by_cases ht : S.Tests lam
  · simp only [LevelledSetup.acyclicKeyGen, LevelledSetup.closedKeyGen, ite_eq_left ht,
      drawRun_bind, ProbComp.eval_bind, PMF.map_bind]
    congr 1
    funext o
    cases o with
    | none => simp only [drawRun_pure, ProbComp.eval_pure, PMF.pure_map, acyclicPublicPart]; rfl
    | some pq =>
      rcases pq with ⟨p, q⟩
      simp only [drawTransition, drawRun_bind, drawRun_pure, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, acyclicPublicPart, encAcyclicPublicKey,
        LevelledSetup.tp, PMF.bind_const]
  · simp only [LevelledSetup.acyclicKeyGen, LevelledSetup.closedKeyGen, ite_eq_right ht,
      drawRun_pure, ProbComp.eval_pure, PMF.pure_map, acyclicPublicPart]

/-- Project a closed view to the public word of the acyclic scheme and its challenge. -/
noncomputable def acyclicViewWord (π : TransitionParams) (v : ClosedView) : List Bool :=
  acyclicPublicPart π v.pk v.evk ++ v.challenge

/-- The capped acyclic view is the projection of the capped closed view. -/
theorem acyclicCappedGame_eq_project (S : LevelledSetup) (lam : ℕ) (b : Bool) :
    S.acyclicCappedGame lam b =
      (S.closedView lam b).run.eval.map (acyclicViewWord (S.tp lam)) := by
  simp only [LevelledSetup.acyclicCappedGame, ProbComp.eval_bind, acyclicKeyGen_eq_project,
    PMF.bind_map, LevelledSetup.closedView,
    drawRun_bind, drawRun_pure, PMF.map_bind, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem exact_initial_eq (P : SchemeParams) (b : Bool) :
    (dcrModulusLaw P.t).bind (fun m => (drawAcyclicHybrid P m.modulus b 0).exactEval) =
      (keyCycleView P b).map (fun v =>
        encAcyclicPublicKey P.toTransitionParams
          ⟨v.modulus, v.modulus, v.matrices, v.maskedExponents, v.monomials⟩ ++
          writeBits (4 * P.t) v.challenge) := by
  rw [keyCycleView, PMF.monad_bind_eq_bind, PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext m
  rw [Sanity.Amend.Acyclic.initial_hybrid, exactEval_bind, PMF.monad_bind_eq_bind, PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext masked
  rcases masked with ⟨A, f, y⟩
  simp only [exactEval_bind, exactEval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map_bind, PMF.pure_map, encAcyclicPublicKey, PMF.bind_const]

/-- The first exact hybrid retains precisely the projected fields of the CYC law. -/
theorem acyclicGame_initial (S : LevelledSetup) (lam : ℕ) (h : S.Tests lam) (b : Bool) :
    S.acyclicGame lam 0 b = (keyCycleView (S.prm lam) b).map fun v =>
      encAcyclicPublicKey (S.tp lam) ⟨v.modulus, v.modulus, v.matrices,
        v.maskedExponents, v.monomials⟩ ++ writeBits (4 * (S.prm lam).t) v.challenge := by
  rw [Sanity.Amend.Acyclic.passing_exact_game _ _ _ _ h]
  exact exact_initial_eq (S.prm lam) b

/-- In the terminal exact hybrid all replaced fields and the challenge are independent of the
bit. -/
theorem acyclicGame_terminal (S : LevelledSetup) (lam : ℕ) :
    S.acyclicGame lam ((rList (S.tp lam)).length + 1) false =
      S.acyclicGame lam ((rList (S.tp lam)).length + 1) true := by
  simp only [LevelledSetup.acyclicGame, LevelledSetup.tp,
    Sanity.Amend.Acyclic.terminal_hybrid_forgets_bit]

/-- At passing parameters, the projected exact closed view is the initial exact hybrid. -/
theorem exact_closedView_project_eq (hs : Statements.lem_samplers) (S : LevelledSetup) (lam : ℕ)
    (h : S.Tests lam) (b : Bool) :
    (S.closedView lam b).exactEval.map (acyclicViewWord (S.tp lam)) = S.acyclicGame lam 0 b := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, _, ha, _, _⟩ := hs
  have hmod := ha (S.prm lam).t (logLam lam) h.t_ge
  rw [acyclicGame_initial S lam h b]
  simp only [LevelledSetup.closedView, LevelledSetup.closedKeyGen, ite_eq_left h,
    exactEval_bind, bind_assoc, hmod, PMF.bind_map, Function.comp_def,
    PMF.map_bind, keyCycleView, PMF.monad_bind_eq_bind]
  congr 1
  funext key
  have hN : key.val.1 * key.val.2 ≠ 0 :=
    Nat.mul_ne_zero key.property.prime_fst.ne_zero key.property.prime_snd.ne_zero
  simp only [drawTransition, exactEval_bind, exactEval_pure, LevelledSetup.closedEnc,
    LevelledSetup.enc, ite_eq_left h, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
    BalancedModulus.Desc.modulus, BalancedModulus.Desc.p, BalancedModulus.Desc.q,
    ite_eq_right hN, exactEval_map, PMF.bind_map, Function.comp_def,
    acyclicViewWord, acyclicPublicPart, PMF.pure_map]

/-- Dropping the monomial encryptions and the repeated modulus preserves the closed sampler
comparison for each fixed challenge bit. -/
theorem acyclicCappedGame_closeTo (hs : Statements.lem_samplers) (S : LevelledSetup) (lam : ℕ)
    (h : S.Tests lam) (b : Bool) :
    CloseTo (S.acyclicCappedGame lam b) (S.acyclicGame lam 0 b)
      (ENNReal.ofReal (keyCycleSamplingError (S.prm lam) lam)) := by
  rw [acyclicCappedGame_eq_project, ← exact_closedView_project_eq hs S lam h b]
  exact (FHE.close_closedView hs S lam h b).map _

end LevelledHE.Lib.Evidence

end
