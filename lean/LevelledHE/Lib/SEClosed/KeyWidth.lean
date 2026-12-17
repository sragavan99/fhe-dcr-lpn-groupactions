module

public import LevelledHE.Lib.SEClosed.Keys
public import LevelledHE.Defs.SE.ClosedTiming
import LevelledHE.Lib.SEClosed.Codecs
import LevelledHE.Lib.Efficiency.SizeBounds
import LevelledHE.Lib.Params.Growth
import LevelledHE.Sanity.Levelled
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Probability

private theorem parsed_evalKey_length {π : SE.TransitionParams} {J : ℕ} {evk : List Bool}
    (h : (SE.readClosedEvaluationKey π J evk).isSome) :
    evk.length = 1 + 12 * π.t + 8 * π.t * J := by
  dsimp only [SE.readClosedEvaluationKey] at h
  split at h
  · exact (ordinaryKeyHeader_eq_true.mp ‹_›).2
  · simp at h

theorem parsed_publicKey_length {π : SE.TransitionParams} {pk : List Bool}
    (h : (SE.readPublicKey π pk).isSome) : pk.length = 1 + 12 * π.t := by
  dsimp only [SE.readPublicKey] at h
  by_cases hw : SE.ordinaryKeyHeader (1 + 3 * (4 * π.t)) pk = true
  · simpa only [show 3 * (4 * π.t) = 12 * π.t by omega] using (ordinaryKeyHeader_eq_true.mp hw).2
  · simp only [ite_eq_right hw, Option.isSome_none, Bool.false_eq_true] at h

theorem parsed_secretKey_length {π : SE.TransitionParams} {sk : List Bool}
    (h : (SE.readSecretKey π sk).isSome) : sk.length = 1 + 4 * π.t + π.ell := by
  dsimp only [SE.readSecretKey] at h
  by_cases hw : SE.ordinaryKeyHeader (1 + 4 * π.t + π.ell) sk = true
  · exact (ordinaryKeyHeader_eq_true.mp hw).2
  · simp only [ite_eq_right hw, Option.isSome_none, Bool.false_eq_true] at h

theorem closedKeyGen_words_length (P : SE.PrimeSampler) (lam : ℕ) {keys : SE.ClosedKeys}
    (hk : keys ∈ (SE.closedKeyGen P lam).eval.support) :
    keys.pk.length ≤ 1 + 12 * (SE.params lam).t ∧
      keys.sk.length ≤ 1 + 4 * (SE.params lam).t + (SE.params lam).ell := by
  by_cases ht : SE.SetupTests lam
  · rcases closedKeyGen_supported P ht hk with rfl | ⟨key, _, rfl⟩
    · exact ⟨Nat.le_add_right _ _, (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩
    · refine ⟨(length_publicKeyWord _ _).le, ?_⟩
      change (SE.secretKeyWord _ _ _ _).length ≤ _
      simp only [SE.secretKeyWord, List.length_cons, List.length_append, Sanity.Levelled.length_writeBits]
      change (4 * (SE.params lam).t + (SE.params lam).ell) + 1 ≤ _
      omega
  · simp only [SE.closedKeyGen, SE.paramsTestsPass, decide_eq_false ht, Bool.false_eq_true, ite_false,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
    rw [hk]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- The dictionaries of passing parameters have polynomial length, so generated and
successfully parsed evaluation keys obey a single bound independent of the sampler.
This uses the dictionary budget as in Part I's key width proof. -/
theorem closedEvalKey_length :
    ∃ p : Polynomial ℕ, ∀ (P : SE.PrimeSampler) lam evk, SE.ClosedEvalKeySupported P lam evk →
      evk.length ≤ p.eval lam := by
  let width := fun lam : ℕ => 1 + 12 * (lam + 1) ^ 4 + 8 * (lam + 1) ^ 4 * (2 * (lam + 2))
  have hw : PolynomiallyBounded width :=
    let u := (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow 4
    ((PolynomiallyBounded.const 1).add ((PolynomiallyBounded.const 12).mul u)).add
      (((PolynomiallyBounded.const 8).mul u).mul
        ((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (PolynomiallyBounded.const 2))))
  obtain ⟨p, hp⟩ := hw.exists_polynomial_le
  refine ⟨p, fun P lam evk hs => ?_⟩
  have hraw (ht : SE.SetupTests lam) : 1 + 12 * (SE.params lam).t +
      8 * (SE.params lam).t * (SE.params lam).J ≤ width lam := by
    have hT : (SE.params lam).t ≤ (lam + 1) ^ 4 :=
      Nat.pow_le_pow_left (Efficiency.logLam_le_succ lam) 4
    have hJ : (SE.params lam).J ≤ 2 * (lam + 2) :=
      ht.dictionary_budget.trans (Lib.Params.pow_clog_le_two_mul (n := lam + 2) (by omega))
    dsimp only [width]
    gcongr
  refine le_trans ?_ (hp lam).2
  rcases hs with ⟨keys, hk, rfl⟩ | ⟨ht, hk⟩
  · by_cases ht : SE.SetupTests lam
    · rcases closedKeyGen_supported P ht hk with rfl | ⟨key, hkey, rfl⟩
      · change 1 ≤ width lam
        unfold width
        omega
      · change (SE.closedEvaluationWord (SE.params lam).t key.publicData key.table).length ≤ width lam
        rw [SE.closedEvaluationWord, List.length_append, length_publicKeyWord, length_flatMap_pairWord,
          hkey.2.2.2.2.1]
        exact hraw ht
    · simp only [SE.closedKeyGen, SE.paramsTestsPass, decide_eq_false ht, Bool.false_eq_true, ite_false,
        ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
      rw [hk]
      exact Nat.zero_le _
  · rw [parsed_evalKey_length hk]
    exact hraw ht

end LevelledHE.Lib.SEClosed

end
