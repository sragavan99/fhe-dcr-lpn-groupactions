module

public import LevelledHE.Defs.Levelled
import LevelledHE.Sanity.Chain
import LevelledHE.Sanity.Levelled

/-! The output forms of KeyGen and Eval in the levelled scheme. -/

@[expose] public section

namespace LevelledHE.Lib.Correct

open Cslib Cslib.Circuits LevelledHE

private theorem length_flatMap_writeBits (k : ℕ) (xs : List ℕ) :
    (xs.flatMap (writeBits k)).length = k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, Sanity.Levelled.length_writeBits, ih,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- Eval always writes full-width lanes on the ordinary branch, including with a dummy key
and at depth zero. -/
theorem eval_length (S : LevelledSetup) (lam : ℕ) (evk : EvaluationKey)
    (C : Σ ℓ, Circuit nandSignature ℓ 1) (cs : List (List Bool))
    (c' : List Bool) (hc' : c' ∈ (ProbComp.eval (S.eval lam evk C cs).run).support) :
    (S.Tests lam → c'.length = 4 * (S.prm lam).t * (S.prm lam).nu) ∧
      (¬ S.Tests lam → c'.length = 1) := by
  classical
  rw [Sanity.Samplers.support_run] at hc'
  constructor
  · intro h
    simp only [LevelledSetup.eval, ite_eq_left h] at hc'
    cases evk with
    | empty | zero =>
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc'
      subst c'
      exact List.length_replicate
    | key ek =>
      by_cases hz : ek.boundary.length - 1 = 0
      · simp only [ite_eq_left hz, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc'
        subst c'
        cases outWire C.2 <;> simp only [length_flatMap_writeBits, List.length_replicate]
      · simp only [ite_eq_right hz, OracleComp.mem_supportWith_bind_iff,
          OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc'
        obtain ⟨bundles, -, heq⟩ := hc'
        rw [heq, length_flatMap_writeBits, List.length_ofFn]
  · intro h
    simp only [LevelledSetup.eval, ite_eq_right h, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hc'
    subst c'
    rfl

private theorem prime_lt_of_mem_support {t v : ℕ} {avoid : Option ℕ} {p : ℕ} (ht : 1 ≤ t)
    (h : some p ∈ (ProbComp.eval (SamplerRequest.prime t v avoid).sampler.run).support) :
    p < 2 ^ t := by
  rw [ProbComp.support_eval] at h
  unfold CappedSampler.run at h
  let _ := (SamplerRequest.prime t v avoid).sampler.decGood
  have hp := (OracleComp.mem_supportWith_retry h).2
  change p ∈ (primeAttempt t).support at hp
  rw [← ProbComp.support_eval, PMF.mem_support_iff, Sanity.Samplers.eval_primeAttempt t ht] at hp
  split at hp
  · rename_i h
    exact h.2
  · exact (hp rfl).elim

private theorem factors_lt_of_mem_support {t v p q : ℕ} (ht : 1 ≤ t)
    (h : some (p, q) ∈ (ProbComp.eval (drawModulus t v).run).support) :
    p < 2 ^ t ∧ q < 2 ^ t := by
  rw [Sanity.Samplers.support_run] at h
  simp only [drawModulus, drawPrime, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_query] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some p' =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query] at h
    obtain ⟨o', ho', h⟩ := h
    cases o' with
    | none => simp at h
    | some q' =>
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨prime_lt_of_mem_support ht ho, prime_lt_of_mem_support ht ho'⟩

private theorem some_mem_of_mem_option_mapM_id {α : Type} {xs : List (Option α)} {ys : List α}
    (h : xs.mapM id = some ys) {y : α} (hy : y ∈ ys) : some y ∈ xs := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst ys
    simp at hy
  | cons x xs ih =>
    cases x with
    | none => simp [List.mapM_cons] at h
    | some x =>
      cases hxs : xs.mapM id with
      | none => simp [List.mapM_cons, hxs] at h
      | some xs' =>
        simp [List.mapM_cons, hxs] at h
        subst ys
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons.mpr (Or.inr (ih hxs hy))

/-- On the ordinary branch KeyGen returns either the dummy or a real evaluation key with
secret factors below the prescribed bit bound. -/
theorem keyGen_shape_of_tests (S : LevelledSetup) (lam L : ℕ) (h : S.Tests lam)
    (keys : Keys) (hk : keys ∈ (ProbComp.eval (S.keyGen lam L).run).support) :
    keys = Keys.dummy ∨ ∃ ek : EvalKey, keys.evk = .key ek ∧
      ∃ p q : ℕ, keys.sk = .factors p q ∧ p < 2 ^ (S.prm lam).t ∧ q < 2 ^ (S.prm lam).t := by
  classical
  rw [Sanity.Samplers.support_run] at hk
  simp only [LevelledSetup.keyGen, ite_eq_left h, OracleComp.mem_supportWith_bind_iff] at hk
  obtain ⟨bnd, hbnd, inn, -, hk⟩ := hk
  split at hk
  · next bnd' inn' hbnd' _ =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hk
    obtain ⟨keyBits, -, trans, -, rfl⟩ := hk
    refine Or.inr ⟨_, rfl, _, _, rfl, ?_⟩
    have hpairs : ∀ pq ∈ bnd', pq.1 < 2 ^ (S.prm lam).t ∧ pq.2 < 2 ^ (S.prm lam).t := by
      intro pq hpq
      have hsome := some_mem_of_mem_option_mapM_id hbnd' hpq
      have hb := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ hbnd
      obtain ⟨i, _, hi⟩ := List.getElem_of_mem hsome
      have hi' : i < (List.range (L + 1)).length := by rwa [hb.length_eq]
      have hdraw := Sanity.Chain.forall₂_getElem hb i hi' (by assumption)
      rw [hi, ← Sanity.Samplers.support_run] at hdraw
      exact factors_lt_of_mem_support (le_trans (by decide) h.t_ge) hdraw
    by_cases hi : L < bnd'.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hpairs _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
      constructor <;> positivity
  · exact Or.inl hk

/-- The secret key can be written as two t-bit factors, or is empty on the clear branch. -/
theorem keyGen_secret_width (S : LevelledSetup) (lam L : ℕ)
    (keys : Keys) (hk : keys ∈ (ProbComp.eval (S.keyGen lam L).run).support) :
    (¬ S.Tests lam → keys.sk = .empty) ∧
    (S.Tests lam → ∃ p q : ℕ,
      keys.sk = .factors p q ∧ p < 2 ^ (S.prm lam).t ∧ q < 2 ^ (S.prm lam).t) := by
  classical
  constructor
  · intro h
    rw [Sanity.Samplers.support_run] at hk
    simp only [LevelledSetup.keyGen, ite_eq_right h, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hk
    subst keys
    rfl
  · intro h
    rcases keyGen_shape_of_tests S lam L h keys hk with rfl | ⟨_, _, hs⟩
    · exact ⟨0, 0, rfl, by positivity, by positivity⟩
    · exact hs

end LevelledHE.Lib.Correct

end
