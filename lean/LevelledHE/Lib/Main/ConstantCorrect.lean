module

public import LevelledHE.Lib.Main.Wrapper
public import LevelledHE.Statements.lem_paillier
import LevelledHE.Sanity.Chain
import LevelledHE.Sanity.Levelled
import CslibFrontier.Foundations.Data.ZMod.Basic

/-! Correct decryption of a folded constant encrypted at the final boundary modulus. -/

@[expose] public section

namespace LevelledHE.Lib.Main

open Cslib

private theorem supported_prime_size {t v : ℕ} {avoid : Option ℕ} {p : ℕ} (ht : 1 ≤ t)
    (h : some p ∈ (ProbComp.eval (SamplerRequest.prime t v avoid).sampler.run).support) :
    2 ^ (t - 1) ≤ p ∧ p < 2 ^ t := by
  rw [ProbComp.support_eval] at h
  unfold CappedSampler.run at h
  let _ := (SamplerRequest.prime t v avoid).sampler.decGood
  have hp := (OracleComp.mem_supportWith_retry h).2
  change p ∈ (primeAttempt t).support at hp
  rw [← ProbComp.support_eval, PMF.mem_support_iff, Sanity.Samplers.eval_primeAttempt t ht] at hp
  split at hp
  · assumption
  · exact (hp rfl).elim

private theorem pair_primes_of_supported_draw {t v p q : ℕ} (ht : 1 ≤ t)
    (h : some (p, q) ∈ OracleComp.supportWith
      (fun r => (ProbComp.eval (SamplerRequest.sampler r).run).support) (drawModulus t v)) :
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ IsModulus t (p * q) := by
  simp only [drawModulus, drawPrime, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_query] at h
  obtain ⟨op, hp, h⟩ := h
  cases op with
  | none => simp at h
  | some p' =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query] at h
    obtain ⟨oq, hq, h⟩ := h
    cases oq with
    | none => simp at h
    | some q' =>
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hp' := Sanity.Samplers.good_of_mem_support_prime hp
      have hq' := Sanity.Samplers.good_of_mem_support_prime hq
      have hne : _ ≠ _ := fun hpq => hq'.2 (congrArg some hpq.symm)
      obtain ⟨hplo, hphi⟩ := supported_prime_size ht hp
      obtain ⟨hqlo, hqhi⟩ := supported_prime_size ht hq
      exact ⟨hp'.1, hq'.1, hne, _, _, hp'.1, hq'.1, hne, hplo, hphi, hqlo, hqhi, rfl⟩

private theorem mapM_some_eq_map_some {α : Type} {xs : List (Option α)} {ys : List α}
    (h : xs.mapM id = some ys) : xs = ys.map some := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst ys
    rfl
  | cons o xs ih =>
    cases o with
    | none => simp [List.mapM_cons] at h
    | some a =>
      cases htail : xs.mapM id with
      | none => simp [List.mapM_cons, htail] at h
      | some ys' =>
        simp [List.mapM_cons, htail] at h
        subst ys
        rw [ih htail]
        rfl

/-- The factors written into a nondummy key are the ordered distinct primes of its last
successful boundary draw. -/
theorem secret_factors_prime (S : LevelledSetup) (L n : ℕ) (keys : Keys) (ht : S.Tests n)
    (hk : keys ∈ (ProbComp.eval (S.keyGen n L).run).support) (ek : EvalKey) (p q : ℕ)
    (he : keys.evk = .key ek) (hs : keys.sk = .factors p q) :
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ IsModulus (S.prm n).t (p * q) := by
  classical
  rw [Sanity.Samplers.support_run] at hk
  simp only [LevelledSetup.keyGen, ite_eq_left ht, OracleComp.mem_supportWith_bind_iff] at hk
  obtain ⟨raw, hraw, inner, _, hk⟩ := hk
  split at hk
  · next bnd inn hbnd _ =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hk
    obtain ⟨keyBits, _, trans, _, rfl⟩ := hk
    simp only [SecretKey.factors.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have hsupp := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ hraw
    have hlen : bnd.length = L + 1 := by
      have hrawlen : raw.length = L + 1 := hsupp.length_eq.symm.trans List.length_range
      rwa [mapM_some_eq_map_some hbnd, List.length_map] at hrawlen
    have hi : L < bnd.length := by omega
    have hi' : L < raw.length := by rw [mapM_some_eq_map_some hbnd, List.length_map]; exact hi
    have hdraw := Sanity.Chain.forall₂_getElem hsupp L (by simp) hi'
    have helem : raw[L]? = some (some bnd[L]) := by
      rw [mapM_some_eq_map_some hbnd, List.getElem?_map, List.getElem?_eq_getElem hi]
      rfl
    have helem' : raw[L] = some bnd[L] := by
      simpa only [List.getElem?_eq_getElem hi', Option.some.injEq] using helem
    rw [helem'] at hdraw
    rw [List.getD_eq_getElem _ _ hi]
    exact pair_primes_of_supported_draw ((by decide : 1 ≤ 64).trans ht.t_ge) hdraw
  · have h : keys = Keys.dummy := hk
    subst keys
    cases he

/-- The final indexed boundary entry is also the final entry of the public boundary list. -/
theorem last_boundary_eq (S : LevelledSetup) (n L : ℕ) (keys : Keys) (ht : S.Tests n)
    (hk : keys ∈ (ProbComp.eval (S.keyGen n L).run).support) (ek : EvalKey) (p q : ℕ)
    (he : keys.evk = .key ek) (hs : keys.sk = .factors p q) :
    ek.boundary.getLastD 0 = p * q := by
  obtain ⟨hLen, hN⟩ := Sanity.Levelled.keyGen_run_boundary_factors S n L ht keys hk ek p q he hs
  simpa only [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hLen, Nat.add_sub_cancel,
    ← List.getD_eq_getElem?_getD] using hN

/-- Every lane is written with `4t` bits, giving the ordinary ciphertext width. -/
theorem constantBundle_length (S : LevelledSetup) (n N : ℕ) (b : Bool) :
    (constantBundle S n N b).length = 4 * (S.prm n).t * (S.prm n).nu := by
  simp [constantBundle, List.length_flatMap, Sanity.Levelled.length_writeBits, Nat.mul_comm]

private theorem decExpOfFactors_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    decExpOfFactors p q = decExpOne (p * q) := by
  rw [decExpOfFactors, decExpOne, decExp, Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne),
    Nat.totient_prime hp, Nat.totient_prime hq, Int.cast_one, one_mul]

private theorem constant_lane_decrypt (hPaillier : Statements.lem_paillier)
    {t p q : ℕ} (ht : 3 ≤ t) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hN : IsModulus t (p * q)) (b : Bool) :
    laneBit (p * q) (decExpOfFactors p q) (1 + p * q * (if b then p * q / 2 else 0)) = b := by
  let N := p * q
  let μ := if b then N / 2 else 0
  let c := 1 + N * μ
  have hN₄ : 4 ≤ N := Nat.mul_le_mul hp.two_le hq.two_le
  have hN₀ : 0 < N := by omega
  have hμ : μ < N := by cases b <;> simp [μ] <;> omega
  have hcop : c.Coprime N := (Nat.coprime_add_mul_left_left 1 N μ).2 (Nat.coprime_one_left N)
  let u : (ZMod (N ^ 2))ˣ := ZMod.unitOfCoprime c (hcop.pow_right 2)
  have hu : (u : ZMod (N ^ 2)) = (c : ZMod (N ^ 2)) := ZMod.coe_unitOfCoprime _ _
  have hpt : IsPlaintext N u μ := by
    refine ⟨hμ, 1, isUnit_one, ?_⟩
    rw [hu, one_pow, mul_one, ZMod.one_add_natCast_pow]
    push_cast [c]
    ring
  have hdec := ((hPaillier t N ht hN).2.2.1 u μ hpt).2.2
  change laneBit N (decExpOfFactors p q) c = b
  rw [laneBit, ite_eq_left hcop, decExpOfFactors_eq hp hq hne, ← hu,
    ← Units.val_pow_eq_pow_val, hdec]
  have hquot : (1 + N * μ - 1) / N = μ := by
    rw [Nat.add_comm 1, Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_div_cancel _ hN₀]
  rw [hquot]
  cases b
  · simp only [μ, Bool.false_eq_true, ite_false, decodeBit, decide_eq_false_iff_not]
    omega
  · simp only [μ, ite_true, decodeBit, decide_eq_true_eq]
    omega

/-- The deterministic clean-lane bundle of a public constant decrypts to that bit. -/
theorem dec_constantBundle (hPaillier : Statements.lem_paillier) (S : LevelledSetup)
    (n p q : ℕ) (ht : S.Tests n) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hN : IsModulus (S.prm n).t (p * q)) (b : Bool) :
    S.dec n (.factors p q) (constantBundle S n (p * q) b) = b := by
  let N := p * q
  let μ := if b then N / 2 else 0
  let c := 1 + N * μ
  have hN₄ : 4 ≤ N := Nat.mul_le_mul hp.two_le hq.two_le
  have hN₀ : 0 < N := by omega
  have hμ : μ < N := by cases b <;> simp [μ] <;> omega
  have ht₃ : 3 ≤ (S.prm n).t := (by decide : 3 ≤ 64).trans ht.t_ge
  have hlt : c < N ^ 2 := by
    have hm := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hμ)
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, ← pow_two] at hm
    dsimp only [c]
    omega
  have hc := hlt.trans (hPaillier _ N ht₃ hN).2.2.2.2.1
  have hnonzero : p * q ≠ 0 := hN₀.ne'
  have hν : 1 ≤ (S.prm n).nu := (by decide : 1 ≤ 4096).trans (Sanity.Levelled.nu_ge S n)
  simp only [LevelledSetup.dec, ite_eq_left ht, ite_eq_right hnonzero, constantBundle]
  rw [Sanity.Levelled.lanes_replicate _ _ _ hc, Sanity.Levelled.majorityBit_replicate _ hν]
  exact constant_lane_decrypt hPaillier ht₃ hp hq hne hN b

end LevelledHE.Lib.Main

end
