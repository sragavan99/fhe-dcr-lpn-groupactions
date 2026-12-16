module

public import LevelledHE.Defs.Closed
public import LevelledHE.Statements.lem_admissible
public import LevelledHE.Statements.lem_paillier
public import LevelledHE.Statements.lem_samplers
import LevelledHE.Lib.Lanes.TransitionSupport
import LevelledHE.Lib.Lanes.KeySupport
import LevelledHE.Lib.Secure.DrawCount
import LevelledHE.Lib.Params.Growth
import LevelledHE.Lib.Samplers.Retry
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Languages.Probabilistic.Notation

/-! The closed KeyGen produces a valid self-transition unless the modulus draw exhausts. -/

@[expose] public section

namespace LevelledHE.Lib.ClosedAlt

open Cslib Cslib.Probability Lib.Lanes
open scoped ENNReal

/-- An ordinary closed key, including a witness for its self-transition mask. -/
inductive ValidClosedKeys (S : LevelledSetup) (lam : ℕ) : ClosedKeys → Prop where
  | ordinary {p q : ℕ} {d : TransitionData} {key : TransitionKey (S.tp lam)}
      (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hN : IsModulus (S.prm lam).t (p * q))
      (hsrc : d.N = p * q) (hpub : key.pub = d.toPublic (S.tp lam)) (hk : key.IsClosed) :
      ValidClosedKeys S lam ⟨.modulus (p * q), .key d, .factors p q⟩

private noncomputable abbrev cappedLaw (q : SamplerRequest) := ProbComp.eval q.sampler.run

private theorem factors_prime_of_mem {t v p q : ℕ}
    (h : some (p, q) ∈ OracleComp.supportWith (fun r => (cappedLaw r).support) (drawModulus t v)) :
    p.Prime ∧ q.Prime ∧ p ≠ q := by
  simp only [drawModulus, drawPrime, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_query] at h
  obtain ⟨a, ha, h⟩ := h
  cases a with
  | none => simp at h
  | some p' =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query] at h
    obtain ⟨b, hb, h⟩ := h
    cases b with
    | none => simp at h
    | some q' =>
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hp := Sanity.Samplers.good_of_mem_support_prime ha
      have hq := Sanity.Samplers.good_of_mem_support_prime hb
      exact ⟨hp.1, hq.1, fun he => hq.2 (congrArg some he.symm)⟩

private theorem key_valid_of_some
    (ha : Statements.lem_admissible) (hs : Statements.lem_samplers) (hpai : Statements.lem_paillier)
    (S : LevelledSetup) (lam : ℕ) (ht : S.Tests lam) {p q : ℕ}
    (hpq : some (p, q) ∈ OracleComp.supportWith (fun r => (cappedLaw r).support)
      (drawModulus (S.prm lam).t (logLam lam)))
    {keys : ClosedKeys}
    (hkeys : keys ∈ (OracleComp.evalWith cappedLaw (do
      let (d, _) ← drawTransition (S.prm lam) (p * q) (p * q)
      pure ⟨.modulus (p * q), .key d, .factors p q⟩)).support) :
    ValidClosedKeys S lam keys := by
  rw [OracleComp.evalWith_bind, PMF.mem_support_bind_iff] at hkeys
  obtain ⟨⟨d, f⟩, hdraw, hkeys⟩ := hkeys
  simp only [OracleComp.evalWith_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys
  subst keys
  rw [← eval_run_eq_evalWith] at hdraw
  obtain ⟨hp, hq, hne⟩ := factors_prime_of_mem hpq
  have ht' : 1 ≤ (S.prm lam).t := (by decide : 1 ≤ 64).trans ht.t_ge
  have hN : IsModulus (S.prm lam).t (p * q) := Lib.Secure.isModulus_of_mem_drawModulus ht' hpq
  obtain ⟨hsrc, hdst⟩ := endpoints_of_mem_drawTransition hdraw
  have hAdm := ((ha S.alpha S.theta S.delta' lam).2 ht).1
  obtain ⟨mask, hValid⟩ := drawTransition_valid hs hpai (S.prm lam) hAdm hN hN hdraw
  exact .ordinary (key := ⟨d.toPublic (S.tp lam), mask⟩) hp hq hne hN hsrc rfl
    ⟨hValid, hdst.trans hsrc.symm⟩

private theorem draw_modulus_failure_le (hs : Statements.lem_samplers)
    {t v : ℕ} (ht : 64 ≤ t) :
    Pr[OracleComp.evalWith cappedLaw (drawModulus t v), {none}] ≤
      2 * Real.exp (-8 * (v : ℝ) ^ 2) := by
  classical
  let e := Real.exp (-8 * (v : ℝ) ^ 2)
  let ε := ENNReal.ofReal e
  have hcap (avoid : Option ℕ) : cappedLaw (.prime t v avoid) none ≤ ε :=
    (hs.1 t v ht).2.2.1 avoid
  have hbound : (OracleComp.evalWith cappedLaw (drawModulus t v)).toOuterMeasure {none} ≤
      2 * ε := by
    unfold drawModulus drawPrime
    rw [OracleComp.evalWith_bind, OracleComp.evalWith_query, two_mul]
    refine (PMF.toOuterMeasure_bind_le_add _ _ {none} {none} ε ?_).trans ?_
    · rintro (_ | p) _ h
      · exact (h (by simp)).elim
      · rw [OracleComp.evalWith_bind, OracleComp.evalWith_query,
          PMF.toOuterMeasure_bind_apply, tsum_eq_single none]
        · simpa [OracleComp.evalWith_pure, PMF.toOuterMeasure_pure_apply] using hcap (some p)
        · rintro (_ | q) hq
          · exact (hq rfl).elim
          · simp [OracleComp.evalWith_pure, PMF.toOuterMeasure_pure_apply]
    · rw [PMF.toOuterMeasure_apply_singleton]
      exact add_le_add (hcap none) le_rfl
  have hfin : 2 * ε ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have he : 0 ≤ e := Real.exp_nonneg _
  calc
    _ ≤ (2 * ε).toReal := ENNReal.toReal_mono hfin hbound
    _ = 2 * e := by
      rw [ENNReal.toReal_mul, show ε.toReal = e from ENNReal.toReal_ofReal he]
      norm_num

private theorem two_exp_le_closedError (lam : ℕ) :
    2 * Real.exp (-8 * (logLam lam : ℝ) ^ 2) ≤ closedError lam := by
  let v := (logLam lam : ℝ)
  have hv : 1 ≤ v := by
    change (1 : ℝ) ≤ (logLam lam : ℝ)
    exact_mod_cast Lib.Params.one_le_logLam lam
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hloglam0 : 0 ≤ Real.logb 2 (lam : ℝ) := by
    cases lam with
    | zero => simp
    | succ n => exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_pos n)
  have hloglam : Real.logb 2 (lam : ℝ) ≤ v := by
    cases lam with
    | zero => simp [v]
    | succ n => exact Lib.Params.logSize_le_logLam _ (Nat.succ_pos n)
  have hp := mul_le_mul_of_nonneg_right hlog (sq_nonneg v)
  calc
    _ = Real.exp (Real.log 2 + -8 * v ^ 2) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (Real.log 2 * -(v ^ 2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hlog, hv, sq_nonneg (v - 1), hp]
    _ = (2 : ℝ) ^ (-(v ^ 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
    _ ≤ closedError lam := by
      unfold closedError
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hsq := pow_le_pow_left₀ hloglam0 hloglam 2
      linarith only [hsq]

/-- Only exhaustion of one of the two prime draws can produce an invalid key. -/
theorem closedKeyGen_invalid_probability
    (ha : Statements.lem_admissible) (hs : Statements.lem_samplers) (hpai : Statements.lem_paillier)
    (S : LevelledSetup) (lam : ℕ) (ht : S.Tests lam) :
    Pr[ProbComp.eval (DrawComp.run (S.closedKeyGen lam)),
      {keys | ¬ ValidClosedKeys S lam keys}] ≤ closedError lam := by
  classical
  rw [eval_run_eq_evalWith, LevelledSetup.closedKeyGen, ite_eq_left ht, OracleComp.evalWith_bind]
  let law := OracleComp.evalWith cappedLaw (drawModulus (S.prm lam).t (logLam lam))
  let ok : Set (Option (ℕ × ℕ)) := {none}ᶜ
  calc
    _ ≤ Pr[law, okᶜ] + 0 := by
      refine PMF.toOuterMeasure_bind_failure_toReal_le law _ ok _ le_rfl ?_
      intro a ha' hsome
      cases a with
      | none => exact (hsome rfl).elim
      | some pq =>
        obtain ⟨p, q⟩ := pq
        rw [show law = OracleComp.evalWith cappedLaw (drawModulus (S.prm lam).t (logLam lam)) from rfl,
          OracleComp.support_evalWith] at ha'
        have hz := PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
          (s := {keys | ¬ ValidClosedKeys S lam keys}) fun keys hk hbad =>
          hbad (key_valid_of_some ha hs hpai S lam ht ha' hk)
        exact le_of_eq (by rw [hz, ENNReal.toReal_zero])
    _ ≤ 2 * Real.exp (-8 * (logLam lam : ℝ) ^ 2) := by
      simpa only [ok, law, compl_compl, add_zero] using draw_modulus_failure_le (t := (S.prm lam).t) hs ht.t_ge
    _ ≤ closedError lam := two_exp_le_closedError lam

end LevelledHE.Lib.ClosedAlt

end
