module

public import LevelledHE.Statements.lem_se_derived_bits
public import LevelledHE.Proofs.lem_se_pair
public import LevelledHE.Proofs.lem_se_admissible
public import LevelledHE.Lib.GRead.Dictionary

@[expose] public section

namespace LevelledHE

open SE Lib.SEPairs

/-- Apply the pair-power and phase clauses to the singleton table row. -/
private theorem se_derivedBit_of_mem {π : SE.TransitionParams} (key : SE.TransitionKey π)
    (valid : key.Valid) (i : SE.Var π) (hi : {i} ∈ SE.dictionary π) :
    let N := key.pub.N
    let b := SE.truePoint key.src i
    let c := SE.derivedBit key.pub i
    SE.IsPairPlaintext N key.dst c (N / 2 * b.toNat) ∧
      SE.EncryptsBit N key.dst c b (1 / (2 * (Nstar π.t : ℝ))) := by
  dsimp only
  let N := key.pub.N
  have hN : 0 < N := (Nat.pow_pos (by decide : 0 < 2)).trans_le valid.modulus.2.1
  let : NeZero N := ⟨hN.ne'⟩
  let b := SE.truePoint key.src i
  have hmon : SE.IsPairPlaintext N key.dst (key.pub.monomials {i}) b.toNat := by
    simpa [SE.monomialValue, b] using valid.monomial_plaintext {i} hi
  have hpow := pairPow_plaintext hmon ((N / 2 : ℕ) : ℤ)
  have hhalf : N / 2 * b.toNat < N := by
    cases b
    · simpa using hN
    · simpa using Nat.div_lt_self hN (by decide : 1 < 2)
  have hplain : SE.IsPairPlaintext N key.dst (SE.derivedBit key.pub i) (N / 2 * b.toNat) := by
    simpa only [SE.derivedBit, ← Int.natCast_mul, res_natCast', Nat.mod_eq_of_lt hhalf] using hpow
  obtain ⟨⟨μ, hμ, he⟩, _, hbound⟩ :=
    (lem_se_pair π N key.dst valid.modulus).2.2.2.2.2.1 (SE.derivedBit key.pub i) b hplain
  exact ⟨hplain, μ, hμ, he.trans hbound⟩

private theorem se_setupTests_lam_pos {lam : ℕ} (tests : SE.SetupTests lam) : 1 ≤ lam := by
  by_contra! h
  obtain rfl : lam = 0 := by omega
  have ht := tests.t_ge
  change 64 ≤ Nat.clog 2 (0 + 2) ^ 4 at ht
  exact (by decide +kernel : ¬ 64 ≤ Nat.clog 2 (0 + 2) ^ 4) ht

private theorem se_all_derivedBits {π : SE.TransitionParams} (ha : π.Admissible) :
    ∀ key : SE.TransitionKey π, key.Valid → ∀ i : SE.Var π,
      let N := key.pub.N
      let b := SE.truePoint key.src i
      let c := SE.derivedBit key.pub i
      SE.IsPairPlaintext N key.dst c (N / 2 * b.toNat) ∧
        SE.EncryptsBit N key.dst c b (1 / (2 * (Nstar π.t : ℝ))) := by
  intro key valid i
  exact se_derivedBit_of_mem key valid i
    (Lib.GRead.mem_monomialDictionary.mpr (by simpa only [Finset.card_singleton] using ha.d_pos))

theorem lem_se_derived_bits : Statements.lem_se_derived_bits := by
  intro lam tests
  exact @se_all_derivedBits ((SE.params lam).toTransitionParams)
    (((lem_se_admissible lam (se_setupTests_lam_pos tests)).2.2 tests).1)

end LevelledHE

end
