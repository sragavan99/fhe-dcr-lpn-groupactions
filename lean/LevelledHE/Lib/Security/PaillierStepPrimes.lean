module

public import LevelledHE.Defs.Chain
public import LevelledHE.Statements.lem_samplers

/-! Validity of a modulus drawn from the exact Paillier challenge law. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepPrimes.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal

private theorem prime_of_mem_support_exact (hSamplers : Statements.lem_samplers)
    {t v p : ℕ} (ht : 64 ≤ t) {avoid : Option ℕ}
    (h : some p ∈ (SamplerRequest.prime t v avoid).sampler.exact.support) :
    p.Prime ∧ some p ≠ avoid ∧ 2 ^ (t - 1) ≤ p ∧ p < 2 ^ t := by
  unfold CappedSampler.exact OracleComp.totalConditionedSome at h
  split at h
  · rw [OracleComp.conditionedSome, PMF.support_filter] at h
    have hp := h.2
    rw [CappedSampler.attemptOption, ProbComp.eval_map, PMF.mem_support_map_iff] at hp
    obtain ⟨q, hq, he⟩ := hp
    split at he
    · next hgood =>
      injection he with heq
      subst p
      have hq' : q ∈ (ProbComp.eval (primeAttempt t)).support := hq
      rw [PMF.mem_support_iff, (hSamplers.1 t v ht).1 q] at hq'
      split at hq'
      · exact ⟨hgood.1, hgood.2, by assumption⟩
      · exact (hq' rfl).elim
    · cases he
  · simp only [PMF.support_pure, Set.mem_singleton_iff, reduceCtorEq] at h

theorem isModulus_of_exact_drawModulus (hSamplers : Statements.lem_samplers)
    {t v : ℕ} (ht : 64 ≤ t) {pq : ℕ × ℕ}
    (hpq : some pq ∈ (DrawComp.exactEval (drawModulus t v)).support) :
    IsModulus t (modOf pq) := by
  rw [DrawComp.exactEval, exactRun, OracleComp.support_evalWith] at hpq
  simp only [drawModulus, drawPrime, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_query] at hpq
  obtain ⟨x, hx, h⟩ := hpq
  cases x with
  | none => simp at h
  | some p =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query] at h
    obtain ⟨y, hy, h⟩ := h
    cases y with
    | none => simp at h
    | some q =>
      have he : pq = (p, q) := by simpa only [OracleComp.supportWith_pure, Set.mem_singleton_iff,
        Option.some.injEq] using h
      subst pq
      have hp := prime_of_mem_support_exact hSamplers ht hx
      have hq := prime_of_mem_support_exact hSamplers ht hy
      exact ⟨p, q, hp.1, hq.1, fun e => hq.2.1 (congrArg some e.symm), hp.2.2.1, hp.2.2.2,
        hq.2.2.1, hq.2.2.2, rfl⟩

theorem exactEval_drawModulus_dcr (hSamplers : Statements.lem_samplers) (t v : ℕ)
    (ht : 64 ≤ t) :
    DrawComp.exactEval (drawModulus t v) = (dcrModulusLaw t).map fun d => some d.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h, _, _⟩ := hSamplers
  exact h t v ht

theorem isModulus_of_mem_dcrModulusLaw (hSamplers : Statements.lem_samplers)
    {t : ℕ} (ht : 64 ≤ t) {D : BalancedModulus.Desc} (hD : D ∈ (dcrModulusLaw t).support) :
    IsModulus t D.modulus := by
  have hm : some D.val ∈ (DrawComp.exactEval (drawModulus t 0)).support := by
    rw [exactEval_drawModulus_dcr hSamplers _ _ ht]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨D, hD, rfl⟩
  exact isModulus_of_exact_drawModulus hSamplers ht hm

end LevelledHE.Lib.Security

end
