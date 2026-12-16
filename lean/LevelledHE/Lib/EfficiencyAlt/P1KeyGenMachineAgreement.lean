module

public import LevelledHE.Lib.EfficiencyAlt.P1KeyGenMachineLayers
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Languages.Probabilistic.Traverse

/-! Agreement of the factor-based algorithms with the frozen sampler laws.
Ported from the first version's `KeyGenMachineAgreement` module. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability
open Efficiency (drawRun_bind drawRun_pure drawRun_mapM)

private theorem totient_modOf {pq : KeyGenFactors}
    (hpq : pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≠ pq.2) :
    (modOf pq).totient = (pq.1 - 1) * (pq.2 - 1) := by
  rw [modOf, Nat.totient_mul ((Nat.coprime_primes hpq.1 hpq.2.1).2 hpq.2.2),
    Nat.totient_prime hpq.1, Nat.totient_prime hpq.2.1]

private theorem decExpOfFactors_eq_decExpOne {pq : KeyGenFactors}
    (hpq : pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≠ pq.2) :
    decExpOfFactors pq.1 pq.2 = decExpOne (modOf pq) := by
  rw [decExpOfFactors, decExpOne, decExp, totient_modOf hpq, Int.cast_one, one_mul]
  rfl

private theorem prime_keyGenBoundary {s : KeyGenState}
    (hs : KeyGenValidFactors s.1.layers s.1.gamma s.2) {i : ℕ} (hi : i < s.1.layers) :
    (keyGenBoundary s.2 i).1.Prime ∧ (keyGenBoundary s.2 i).2.Prime ∧
      (keyGenBoundary s.2 i).1 ≠ (keyGenBoundary s.2 i).2 := by
  apply hs.boundary_prime
  exact List.getD_mem (0, 0) (by rw [hs.boundary_length]; omega)

private theorem prime_keyGenInner {s : KeyGenState}
    (hs : KeyGenValidFactors s.1.layers s.1.gamma s.2) {i h : ℕ} (hi : i < s.1.layers)
    (hh : h < s.1.gamma) :
    (keyGenInner s i h).1.Prime ∧ (keyGenInner s i h).2.Prime ∧
      (keyGenInner s i h).1 ≠ (keyGenInner s i h).2 := by
  rw [keyGenInner, ite_eq_left hh]
  have hm := List.getD_mem [] (hs.inner_length ▸ hi)
  have hp := hs.inner_prime (s.2.2.getD i []) hm
  exact hp.2 _ (List.getD_mem (0, 0) (hp.1 ▸ hh))

private theorem keyGenBits_eq {s : KeyGenState}
    (hs : KeyGenValidFactors s.1.layers s.1.gamma s.2) :
    keyGenBits s = ((List.range s.1.layers).mapM fun i =>
      drawKeyBits s.1.t (modOf (keyGenInner s i 0))
        (decExpOne (modOf (keyGenBoundary s.2 i))).testBit).run := by
  rw [keyGenBits, drawRun_mapM]
  apply List.mapM_congr_left
  intro i hi
  simp only [decExpOfFactors_eq_decExpOne (prime_keyGenBoundary hs (List.mem_range.mp hi))]

/-- On passing setup tests, supplying the source totient gives the capped transition law. -/
def KeyGenTransitionLaw (S : LevelledSetup)
    (transition : KeyGenTransitionInput → ProbComp KeyGenTransition) : Prop :=
  ∀ lam N N', S.Tests lam →
    ProbComp.eval (transition (lam, N, N', N.totient)) =
      ProbComp.eval (drawTransition (S.prm lam) N N').run

private theorem eval_keyGenTransitions_eq (S : LevelledSetup)
    {transition : KeyGenTransitionInput → ProbComp KeyGenTransition}
    (htransition : KeyGenTransitionLaw S transition) {s : KeyGenState}
    (hTests : S.Tests s.1.lam) (hs : KeyGenValidFactors s.1.layers s.1.gamma s.2) :
    ProbComp.eval (keyGenTransitions transition s) =
      ProbComp.eval ((List.range s.1.layers).mapM fun i =>
        (List.range s.1.gamma).mapM fun h =>
          drawTransition (S.prm s.1.lam) (modOf (keyGenInner s i h))
            (modOf (keyGenInner s i (h + 1)))).run := by
  rw [keyGenTransitions, drawRun_mapM, ProbComp.eval_mapM, ProbComp.eval_mapM]
  apply List.mapM_congr_left
  intro i hi
  simp only [Function.comp_apply, drawRun_mapM, ProbComp.eval_mapM]
  apply List.mapM_congr_left
  intro h hh
  have hp := prime_keyGenInner hs (List.mem_range.mp hi) (List.mem_range.mp hh)
  simp only [Function.comp_apply, keyGenTransitionInput, ← totient_modOf hp]
  exact htransition s.1.lam _ _ hTests

/-- The successful continuation has the frozen law on the support of the factor draws. -/
theorem eval_keyGenAfterFactors_eq (S : LevelledSetup)
    {transition : KeyGenTransitionInput → ProbComp KeyGenTransition}
    (htransition : KeyGenTransitionLaw S transition) {s : KeyGenState}
    (hTests : S.Tests s.1.lam) (hs : KeyGenValidFactors s.1.layers s.1.gamma s.2) :
    ProbComp.eval (keyGenAfterFactors transition s) = ProbComp.eval ((do
      let bits ← (List.range s.1.layers).mapM fun i =>
        drawKeyBits s.1.t (modOf (keyGenInner s i 0))
          (decExpOne (modOf (keyGenBoundary s.2 i))).testBit
      let trans ← (List.range s.1.layers).mapM fun i =>
        (List.range s.1.gamma).mapM fun h =>
          drawTransition (S.prm s.1.lam) (modOf (keyGenInner s i h))
            (modOf (keyGenInner s i (h + 1)))
      pure (keyGenFinish s bits trans) : DrawComp Keys).run) := by
  simp only [keyGenAfterFactors, drawRun_bind, drawRun_pure, ProbComp.eval_bind]
  rw [keyGenBits_eq hs]
  refine congrArg _ (funext fun bits => ?_)
  rw [eval_keyGenTransitions_eq S htransition hTests hs]

end LevelledHE.Lib.EfficiencyAlt

end
