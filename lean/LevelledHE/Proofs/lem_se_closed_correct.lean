module

public import LevelledHE.Statements.lem_se_closed_correct
import LevelledHE.Lib.SEClosed.Basics
import LevelledHE.Lib.SEClosed.Eval
import LevelledHE.Lib.SEClosed.Keys
import LevelledHE.Lib.SELevelled.Distribution

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Lib.SEClosed Lib.SELevelled

set_option maxHeartbeats 600000 in
theorem lem_se_closed_correct : Statements.lem_se_closed_correct := by
  intro lam ht p key hk m C bits inputs hlen hfields hgood
  let words := List.ofFn fun i => (inputs i).flatMap (SE.pairWord p.t)
  let clean (i : Fin m) :=
    SE.closedInputBundle p.t p.nu key.publicData.N ((inputs i).flatMap (SE.pairWord p.t))
  let z := C.eval SE.schemeInterpretation bits 0
  let bound := closedEvalBound lam p.nu (SE.closedGateCount C)
  change Pr[(SE.closedEval lam key.words.evk ⟨m, C⟩ words).run.eval,
      {word | ¬ SE.closedGood lam key.words.sk word z}] ≤ bound ∧ bound ≤ SE.closedError lam
  refine ⟨?_, closedEvalBound_le_closedError lam _⟩
  have hparse : SE.readClosedEvaluationKey p.toTransitionParams p.J key.words.evk =
      some ⟨key.publicData.N, key.table⟩ :=
    readClosedEvaluationKey_words hk (readClosedKey_public hk)
  have hinput : (fun i : Fin m => SE.closedInputBundle p.t p.nu key.publicData.N (words.getD i [])) =
      clean := by
    funext i
    rw [List.getD_eq_getElem _ _ (by simpa only [words, List.length_ofFn] using i.isLt),
      List.getElem_ofFn]
  let prog := SE.closedEvalBundles lam p key.transition.pub C clean
  let write := fun B : List SE.Pair => B.flatMap (SE.pairWord p.t)
  have heval : (SE.closedEval lam key.words.evk ⟨m, C⟩ words).run.eval = prog.run.eval.map write := by
    rw [SE.closedEval, testsPass_of_tests ht, ite_eq_left rfl, SE.closedEvalAt, hparse]
    change (SE.DrawComp.run (SE.closedEvalBundles lam p key.transition.pub C
      (fun i => SE.closedInputBundle p.t p.nu key.publicData.N (words.getD i [])) >>=
        fun B => pure (write B))).eval = _
    rw [hinput, eval_draw_bind]
    simp only [eval_draw_pure]
    exact PMF.bind_pure_comp _ _
  rw [heval, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_toReal_mono_on_support prog.run.eval
    (t := {B | ¬ Ready key.publicData.N key.x z B}) ?_).trans ?_
  · intro B hB hfail hready
    apply hfail
    simp only [SE.closedGood, testsPass_of_tests ht, ite_true]
    refine ⟨key.publicData.N, key.x, B, readClosedKey_secret hk, ?_, hready.2.2⟩
    have hlen' : B.length = p.nu := closedEvalBundles_length lam p _ C clean hB
    have ht0 : 0 < p.t := (by decide : 0 < 64).trans_le ht.t_ge
    have hν : 0 < p.nu := Nat.pow_pos (by decide)
    have hwidth := pair_field_bound hk.2.2.2.2.2.2.modulus
    exact readClosedLanes_pairWord ht0 hν (Or.inr hlen') (fun c hc =>
      ⟨(hready.2.1 c hc).1.trans hwidth, (hready.2.1 c hc).2.trans hwidth⟩)
  · exact closedEvalBundles_ready_failure_le ht hk C bits clean
      (fun i => closedInputBundle_ready ht hk (hlen i) (hfields i) (hgood i))

end LevelledHE

end
