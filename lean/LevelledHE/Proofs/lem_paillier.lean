module

public import LevelledHE.Statements.lem_paillier
public import LevelledHE.Lib.Paillier.Phase
import LevelledHE.Sanity.Paillier

/-! Proof of the paper's Paillier algebra and decoding lemma. -/

@[expose] public section

namespace LevelledHE

open Lib.Paillier

theorem lem_paillier : Statements.lem_paillier := by
  intro t N ht hMod
  obtain ⟨hN, hodd⟩ := one_lt_and_odd_of_isModulus ht hMod
  have : NeZero N := ⟨by omega⟩
  have hcop := coprime_totient_of_isModulus ht hMod
  obtain ⟨hstar, hwidth⟩ := Sanity.Paillier.nstar_le_of_isModulus (by omega) hMod
  refine ⟨hcop, existsUnique_isPlaintext hcop, ?_, ?_, ?_, ?_,
    isPlaintext_encrypt, halfTurnPlaintext_phase hN hodd hstar, decodedBit_eq_of_phaseError_lt hcop⟩
  · intro c μ hμ
    exact ⟨zpow_eq_one_add_mul_res hμ, pow_decExp_eq_one_add_mul_res hcop hμ,
      val_pow_decExpOne hN hcop hμ⟩
  · intro Q
    rw [decExp, sq]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.totient_le N))
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (NeZero.pos N))
  · calc
      N ^ 2 < (2 ^ (2 * t)) ^ 2 := Nat.pow_lt_pow_left hwidth (by decide)
      _ = 2 ^ (4 * t) := by rw [← pow_mul]; congr 1; omega
  · intro c c' μ μ' hμ hμ'
    exact ⟨isPlaintext_mul hcop hμ hμ', fun d =>
      ⟨isPlaintext_zpow hcop hμ d, plaintext_pow_res_eq_zpow hcop hμ d⟩⟩

end LevelledHE

end
