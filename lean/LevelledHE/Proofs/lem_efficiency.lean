module

public import LevelledHE.Statements.lem_efficiency
public import LevelledHE.Lib.Efficiency.Enc
public import LevelledHE.Lib.Efficiency.CoinMachines
public import LevelledHE.Lib.Efficiency.DrawnSlotTidy
public import LevelledHE.Lib.Efficiency.TransitionProgram
public import LevelledHE.Lib.EvalScheduleAlt.EvalScheduleMachine
public import LevelledHE.Lib.Efficiency.DecMachine
public import LevelledHE.Lib.Efficiency.EvalPrefix
public import LevelledHE.Lib.Efficiency.KeyGenLength
public import LevelledHE.Lib.EfficiencyAlt.P1ParamTable
public import LevelledHE.Lib.EfficiencyAlt.P1KeyGenMachine
import LevelledHE.Proofs.lem_admissible
import LevelledHE.Proofs.lem_slot_cost

/-! The algorithms share one polynomial obtained by adding their individual bounds. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM Lib.Efficiency Lib.EfficiencyAlt

/-- On passing setup tests, sample a transition given the source totient, with the encrypted
monomials in dictionary order. See “KeyGen” in the proof of the running-time bounds in
`paper-v2/sections/app_params.tex` at the paper freeze. -/
theorem efficiency_keyGen_transition (S : LevelledSetup)
    (hθ : 0 ≤ S.theta) (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ∃ transition : KeyGenTransitionInput → ProbComp KeyGenTransition,
      IsPPTOn encKeyGenTransitionInput encKeyGenTransition transition ∧
      KeyGenTransitionLaw S transition :=
  ⟨transitionProgram S, isPPTOn_transitionProgram S hθ htable, transitionProgram_law S lem_admissible⟩

theorem lem_efficiency : Statements.lem_efficiency := by
  intro εD δ εL _ _ _ _ S htemplate hgen
  have hθ : 0 ≤ S.theta := zero_le_one.trans htemplate.one_le_theta
  have hparam : ComputableInPolyTime (fun v => S.paramTable (2 ^ v - 2)) encUnary encParamTable :=
    Lib.EfficiencyAlt.paramTable_polyTime S hθ (hθ.trans htemplate.theta_le_alpha)
      htemplate.delta'_pos.le
  have htable := paramTable_at_lambda S hparam
  obtain ⟨pp, hpp⟩ := detTimedOn_of_polyTime (size := fun (_ : Unit) (v : ℕ) => v) hparam
    ⟨Polynomial.X, fun _ v _ => by simp [encUnary_apply]⟩
  obtain ⟨transition, htransition, hlaw⟩ := efficiency_keyGen_transition S hθ htable
  obtain ⟨pk, hk⟩ := keyGen_timed S htable htransition hlaw
  obtain ⟨pl, hl⟩ := exists_polynomial_encEvaluationKey_length_le lem_admissible S
  obtain ⟨pe, he⟩ := exists_timedOn_enc S htable
  obtain ⟨pd, hd⟩ := dec_detTimedOn S hparam
  obtain ⟨_, hcost⟩ := lem_slot_cost S.alpha S.theta S.delta' ⟨εD, δ, εL, htemplate⟩
  have hgiven := (hcost S.nandGen S.identGen).2.2.1
  obtain ⟨_, hslot⟩ := drawn_slot_tidy_of_coefficients S (isPPTOn_slotWithCoins S hθ htable) hgiven
  obtain ⟨pv, hv⟩ := Lib.EvalScheduleAlt.evalSchedule_timedOn lem_admissible S htable
    (prepared_lane_tidy_of_slot S hgen hslot)
  let p := pp + pk + pl + pe + pd + pv
  have hp (n : ℕ) : pp.eval n ≤ p.eval n ∧ pk.eval n ≤ p.eval n ∧ pl.eval n ≤ p.eval n ∧
      pe.eval n ≤ p.eval n ∧ pd.eval n ≤ p.eval n ∧ pv.eval n ≤ p.eval n := by
    simp only [p, Polynomial.eval_add]
    omega
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, eval_take_prefix S⟩
  · refine ⟨fun v => S.paramTable (2 ^ v - 2), paramTable_retract S, ?_⟩
    exact detTimedOn_mono (q := fun _ v => p.eval v) hpp (fun _ v => (hp v).1)
  · exact timedOn_mono hk (fun _ a => (hp ((a.2 + 1) * (a.1 + 1))).2.1)
  · exact fun lam L keys hk =>
      (hl lam L keys hk).trans (Nat.mul_le_mul_left _ (hp lam).2.2.1)
  · exact timedOn_mono he (fun _ a => (hp a.1).2.2.2.1)
  · exact detTimedOn_mono hd (fun _ a => (hp a.1).2.2.2.2.1)
  · exact timedOn_mono hv (fun L a =>
      (hp ((L + 1) ^ 2 * (a.2.2.1.1 + a.2.2.1.2.size + 1) * (a.1 + 1))).2.2.2.2.2)

end LevelledHE

end
