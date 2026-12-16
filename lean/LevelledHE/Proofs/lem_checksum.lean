module

public import LevelledHE.Statements.lem_checksum
public import LevelledHE.Lib.Checksum.DiscreteLog
public import LevelledHE.Proofs.lem_rep

/-! Reconstruct the representative product from the checksum of its selected factors. -/

@[expose] public section

namespace LevelledHE

open Lib.Checksum

/-- The least representatives of the Paillier squarings satisfy the representative search's
input condition. -/
theorem transition_squarings_spec {t N : ℕ} (hN : IsModulus t N)
    {c : ZMod (N ^ 2)} (hc : IsUnit c) (i : ℕ) :
    0 < squarings N c i ∧ squarings N c i < N ^ 2 ∧
      IsUnit ((squarings N c i : ℕ) : ZMod (N ^ 2)) := by
  have hNge := Lib.Decoder.modulus_ge_two hN
  have hsq : 1 < N ^ 2 :=
    (show 1 < 2 ^ 2 by decide).trans_le (Nat.pow_le_pow_left hNge 2)
  let : Fact (1 < N ^ 2) := ⟨hsq⟩
  let : NeZero (N ^ 2) := ⟨by omega⟩
  unfold squarings
  refine ⟨ZMod.val_pos.mpr (hc.pow _).ne_zero, ZMod.val_lt _, ?_⟩
  simpa only [ZMod.natCast_zmod_val] using hc.pow (2 ^ i)

theorem lem_checksum : Statements.lem_checksum := by
  intro π hπ N hN c hc P hP x
  let b (i : Fin (4 * π.t)) := representative π.P N (squarings N c i)
  have hndvd (i : Fin (4 * π.t)) : ¬ P ∣ b i :=
    (lem_rep π hπ N hN (fun i => squarings N c i)
      (fun i => transition_squarings_spec hN hc i)).1 i |>.2.2.2.1 P hP
  have hprime := hπ.prime_P P hP
  have hreconstruct :
      (leastGenerator P : ZMod P) ^ checksum π N c P x =
        (representativeProduct π N (fun i => squarings N c i) x : ZMod P) := by
    rw [representativeProduct, Nat.cast_prod, checksum, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    cases x i
    · simp
    · simp only [ite_true, mul_one, checksumWeights]
      exact pow_dlog_eq hprime (hndvd i)
  refine ⟨?_, hreconstruct, ?_⟩
  · unfold checksum
    calc
      (∑ i : Fin (4 * π.t), checksumWeights π N c P i * (if x i then 1 else 0)) ≤
          ∑ _i : Fin (4 * π.t), (P - 2) := by
        apply Finset.sum_le_sum
        intro i _
        cases x i
        · simp
        · simpa only [ite_true, mul_one, checksumWeights] using dlog_le_sub_two (P := P) (b i)
      _ = 4 * π.t * (P - 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      _ ≤ π.T := hπ.T_ge P hP
  · rw [tab, hreconstruct]

end LevelledHE

end
