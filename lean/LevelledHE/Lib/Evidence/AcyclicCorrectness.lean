module

public import LevelledHE.Lib.Evidence.AcyclicSampling
public import LevelledHE.Lib.Main.Width
import LevelledHE.Lib.ClosedAlt.Words
public import LevelledHE.Statements.lem_paillier
import LevelledHE.Lib.Efficiency.SamplerMachine
import LevelledHE.Lib.Samplers.Retry
import LevelledHE.Lib.Secure.DrawCount
import LevelledHE.Sanity.Chain
import LevelledHE.Sanity.Levelled
import LevelledHE.Sanity.Samplers
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus

@[expose] public section

namespace LevelledHE.Lib.Evidence

open Cslib Cslib.Crypto Cslib.Probability
open Lib.Efficiency (drawRun_bind drawRun_pure)
open scoped ENNReal

private theorem length_writeLanes (w : ℕ) (xs : List ℕ) :
    (xs.flatMap (writeBits w)).length = w * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Sanity.Levelled.length_writeBits,
      ih, Nat.mul_succ, Nat.add_comm]

private theorem closedGateBundle_length (S : LevelledSetup) (lam : ℕ)
    {pub : TransitionPublic (S.tp lam)} {ty : NodeType} {operands : List (List ℕ)}
    {count : ℕ} {bundle : List ℕ}
    (h : bundle ∈ OracleComp.supportWith (fun q => (ProbComp.eval q.sampler.run).support)
      (S.closedGateBundle lam pub ty operands count)) : bundle.length = count := by
  change bundle ∈ OracleComp.supportWith (fun q => (ProbComp.eval q.sampler.run).support)
    ((List.range count).mapM fun _ => S.closedLane lam pub ty operands) at h
  have hlen := (Sanity.Chain.forall₂_of_mem_supportWith_mapM
    (fun _ : ℕ => S.closedLane lam pub ty operands) (List.range count) bundle h).length_eq.symm
  simpa only [List.length_range] using hlen

attribute [local irreducible] LevelledHE.LevelledSetup.closedGateBundle

/-- Every output of the typed closed evaluator has the fixed width for its setup branch. -/
theorem closedEval_length (S : LevelledSetup) (lam : ℕ) (evk : ClosedEvaluationKey)
    (C : Σ ℓ, NandCircuit ℓ 1) (cs : List (List Bool)) {c : List Bool}
    (hc : c ∈ (S.closedEval lam evk C cs).run.eval.support) :
    c.length = Main.ciphertextWidth S lam := by
  classical
  rw [Sanity.Samplers.support_run] at hc
  by_cases ht : S.Tests lam
  · rw [Main.ciphertextWidth, ite_eq_left ht]
    cases evk with
    | empty | zero =>
      simp only [LevelledSetup.closedEval, ite_eq_left ht,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc
      subst c
      exact List.length_replicate
    | key d =>
      simp only [LevelledSetup.closedEval, ite_eq_left ht, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc
      obtain ⟨bundle, hb, rfl⟩ := hc
      simp only [LevelledSetup.closedEvalBundles, OracleComp.mem_supportWith_bind_iff] at hb
      obtain ⟨_, _, h⟩ := hb
      have hlen := closedGateBundle_length S lam (pub := d.toPublic (S.tp lam)) (ty := .ident) h
      rw [length_writeLanes, hlen]
  · simp only [LevelledSetup.closedEval, Main.ciphertextWidth, ite_eq_right ht,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc ⊢
    subst c
    rfl

private noncomputable abbrev cappedSupport (r : SamplerRequest) :=
  (ProbComp.eval r.sampler.run).support

private theorem factors_of_mem_drawModulus {t v p q : ℕ}
    (h : some (p, q) ∈ OracleComp.supportWith cappedSupport (drawModulus t v)) :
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

/-- The three forms of generated acyclic keys, including the modulus and its factors. -/
inductive AcyclicKeyShape (S : LevelledSetup) (lam : ℕ) :
    (PublicKey × List Bool) × SecretKey → Prop
  | clear (ht : ¬ S.Tests lam) : AcyclicKeyShape S lam ((.empty, []), .empty)
  | dummy (ht : S.Tests lam) :
      AcyclicKeyShape S lam ((.modulus 0, writeBits (4 * (S.prm lam).t) 0), .factors 0 0)
  | ordinary {p q : ℕ} {A : List (List (List ℕ))} {y : List (List ℕ)}
      (ht : S.Tests lam) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
      (hN : IsModulus (S.prm lam).t (p * q)) :
      AcyclicKeyShape S lam ((.modulus (p * q),
        encAcyclicPublicKey (S.tp lam) ⟨p * q, p * q, A, y, []⟩), .factors p q)

/-- Supported acyclic keys either use the clear branch, are dummy, or have correctly paired
prime factors and public modulus. -/
theorem acyclicKeyShape_of_mem (S : LevelledSetup) (lam : ℕ)
    {keys : (PublicKey × List Bool) × SecretKey}
    (h : keys ∈ (S.acyclicKeyGen lam).run.eval.support) :
    AcyclicKeyShape S lam keys := by
  classical
  rw [Sanity.Samplers.support_run] at h
  by_cases ht : S.Tests lam
  · simp only [LevelledSetup.acyclicKeyGen, ite_eq_left ht,
      OracleComp.mem_supportWith_bind_iff] at h
    obtain ⟨o, ho, h⟩ := h
    cases o with
    | none =>
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at h
      subst keys
      exact .dummy ht
    | some pq =>
      rcases pq with ⟨p, q⟩
      simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at h
      obtain ⟨⟨A, f, y⟩, _, rfl⟩ := h
      have ht₁ : 1 ≤ (S.prm lam).t := (by decide : 1 ≤ 64).trans ht.t_ge
      obtain ⟨hp, hq, hne⟩ := factors_of_mem_drawModulus ho
      exact .ordinary ht hp hq hne (Lib.Secure.isModulus_of_mem_drawModulus ht₁ ho)
  · simp only [LevelledSetup.acyclicKeyGen, ite_eq_right ht, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at h
    subst keys
    exact .clear ht

/-- Fresh closed encryptions decrypt to the intended bit on every non-dummy acyclic key. -/
theorem acyclic_fresh_correct (hs : Statements.lem_samplers) (hpai : Statements.lem_paillier)
    (S : LevelledSetup) (lam : ℕ) (b : Bool) (keys : (PublicKey × List Bool) × SecretKey)
    (hk : keys ∈ (S.acyclicKeyGen lam).run.eval.support) (hnd : keys.1.1 ≠ .modulus 0)
    {c : List Bool} (hc : c ∈ (S.closedEnc lam keys.1.1 b).run.eval.support) :
    S.closedDec lam keys.2 c = b := by
  classical
  cases acyclicKeyShape_of_mem S lam hk with
  | clear ht =>
    simp only [LevelledSetup.closedEnc, LevelledSetup.enc, ite_eq_right ht, drawRun_pure,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    subst c
    simp only [LevelledSetup.closedDec, ite_eq_right ht, List.headD_cons]
  | dummy _ => exact (hnd rfl).elim
  | ordinary ht hp hq hne hN =>
    exact ClosedAlt.closedDec_eq_of_good hpai S lam ht hp hq hne hN
      (ClosedAlt.closedEnc_good hs hpai S lam ht hN b hc)

private theorem drawModulus_failure_le (hs : Statements.lem_samplers)
    {t v : ℕ} (ht : 64 ≤ t) :
    Pr[(drawModulus t v).run.eval, {none}] ≤ 2 * Real.exp (-8 * (v : ℝ) ^ 2) := by
  let e := Real.exp (-8 * (v : ℝ) ^ 2)
  let ε : ℝ≥0∞ := ENNReal.ofReal e
  have hp := Lib.Samplers.closeTo_cappedRun_exactRun
    (Lib.Secure.drawsAtMost_drawModulus (hs.1 t v ht).2.2.1)
  have hc : CloseTo (drawModulus t v).run.eval (drawModulus t v).exactEval (2 * ε) := by
    simpa only [DrawComp.run, DrawComp.exactEval, Nat.cast_ofNat] using hp
  obtain ⟨_, _, _, _, _, _, _, _, _, hex, _, _⟩ := hs
  have hbound := hc {none}
  rw [hex t v ht, PMF.toOuterMeasure_map_apply] at hbound
  have hpre : (fun d : BalancedModulus.Desc => some d.val) ⁻¹' {none} = ∅ := by
    ext d
    simp
  simp only [hpre, MeasureTheory.measure_empty, zero_add] at hbound
  calc
    _ ≤ (2 * ε).toReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hbound
    _ = _ := by simp [ε, e, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- The only dummy branch is exhaustion of either of the two prime samplers. -/
theorem acyclicKeyGen_dummy_le (hs : Statements.lem_samplers) (S : LevelledSetup) (lam : ℕ) :
    Pr[(S.acyclicKeyGen lam).run.eval, {keys | keys.1.1 = PublicKey.modulus 0}] ≤
      2 * Real.exp (-(8 * (logLam lam : ℝ) ^ 2)) := by
  classical
  let ev : Set ((PublicKey × List Bool) × SecretKey) := {keys | keys.1.1 = .modulus 0}
  change Pr[(S.acyclicKeyGen lam).run.eval, ev] ≤ _
  by_cases ht : S.Tests lam
  · simp only [LevelledSetup.acyclicKeyGen, ite_eq_left ht, drawRun_bind, ProbComp.eval_bind]
    let law := (drawModulus (S.prm lam).t (logLam lam)).run.eval
    refine (PMF.toOuterMeasure_bind_failure_toReal_le law _ {none}ᶜ ev (error := 0) le_rfl ?_).trans ?_
    · rintro (_ | ⟨p, q⟩) ho hsome
      · exact (hsome rfl).elim
      · rw [show law = (drawModulus (S.prm lam).t (logLam lam)).run.eval from rfl,
          Sanity.Samplers.support_run] at ho
        obtain ⟨hp, hq, _⟩ := factors_of_mem_drawModulus ho
        have hN := (Nat.mul_pos hp.pos hq.pos).ne'
        simp only [drawRun_bind, ProbComp.eval_bind]
        apply le_of_eq
        rw [PMF.toOuterMeasure_bind_apply]
        simp [drawRun_pure, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply, ev, hN]
    · rw [compl_compl, add_zero]
      change Pr[(drawModulus (S.prm lam).t (logLam lam)).run.eval, {none}] ≤ _
      have he : -(8 * (logLam lam : ℝ) ^ 2) = -8 * (logLam lam : ℝ) ^ 2 := (neg_mul _ _).symm
      rw [he]
      exact drawModulus_failure_le (v := logLam lam) hs ht.t_ge
  · simp [LevelledSetup.acyclicKeyGen, ht, drawRun_pure, ProbComp.eval_pure,
      PMF.toOuterMeasure_pure_apply, ev, Real.exp_nonneg]

end LevelledHE.Lib.Evidence

end
