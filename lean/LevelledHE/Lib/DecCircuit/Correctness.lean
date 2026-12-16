module

public import LevelledHE.Statements.lem_paillier
public import LevelledHE.Statements.lem_dec_circuit

/-! The selected product at the decryption exponent, as in part (a). -/

@[expose] public section

namespace LevelledHE.Lib.DecCircuit

open scoped BigOperators

private theorem sum_bits_eq_ofBits {n : ℕ} (x : Fin n → Bool) :
    (∑ i : Fin n, 2 ^ (i : ℕ) * (x i).toNat) = Nat.ofBits x := by
  induction n with
  | zero => simp [Nat.ofBits]
  | succ n ih =>
    rw [Nat.ofBits_succ, ← ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Function.comp_apply, pow_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

/-- The integer product selected by an exponent's bits reduces to the ciphertext
raised to that exponent. -/
theorem selected_product_mod (t N : ℕ) [NeZero (N ^ 2)] (c : ZMod (N ^ 2)) {e : ℕ}
    (he : e < 2 ^ (4 * t)) :
    selectedProduct t (List.ofFn fun i : Fin (4 * t) => (c ^ 2 ^ (i : ℕ)).val)
      (fun i => e.testBit i) % N ^ 2 = (c ^ e).val := by
  have hpow :
      (selectedProduct t (List.ofFn fun i : Fin (4 * t) => (c ^ 2 ^ (i : ℕ)).val)
        (fun i => e.testBit i) : ZMod (N ^ 2)) = c ^ e := by
    unfold selectedProduct
    rw [Nat.cast_prod]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt,
      dite_true, Option.getD_some, Nat.cast_pow, ZMod.natCast_zmod_val,
      ← pow_mul, Finset.prod_pow_eq_pow_sum, sum_bits_eq_ofBits, Nat.ofBits_testBit,
      Nat.mod_eq_of_lt he]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hpow

private theorem dec_eq_decodeBit_of_product_mod {t N : ℕ} {cs : List ℕ}
    {x : Fin (4 * t) → Bool} {μ : ℕ} (hN : 0 < N)
    (h : selectedProduct t cs x % N ^ 2 = 1 + N * μ) :
    dec t N cs x = decodeBit N μ := by
  unfold dec decodeBit
  rw [h]
  have hmul (a b : ℕ) : (1 + N * a ≤ 1 + N * b) ↔ a ≤ b := by
    constructor
    · intro hle
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hle) hN
    · intro hle
      exact Nat.add_le_add_left (Nat.mul_le_mul_left N hle) 1
  simp only [hmul]

/-- The circuit's product test at the bits of `D_N` agrees with Paillier decryption. -/
theorem dec_eq_decoded_bit (paillier : Statements.lem_paillier)
    (t N : ℕ) (ht : 64 ≤ t) (hmod : IsModulus t N)
    (c : ZMod (N ^ 2)) (hc : IsUnit c) :
    dec t N (List.ofFn fun i : Fin (4 * t) => (c ^ 2 ^ (i : ℕ)).val)
      (fun i => (decExpOne N).testBit i) = decodedBit N c := by
  have hN : 0 < N := by
    obtain ⟨p, q, hp, hq, _, _, _, _, _, rfl⟩ := hmod
    exact Nat.mul_pos hp.pos hq.pos
  let _ : NeZero (N ^ 2) := ⟨Nat.ne_of_gt (Nat.pow_pos hN)⟩
  obtain ⟨u, rfl⟩ := hc
  obtain ⟨_, hunique, hdecrypt, hexp, hwidth, _⟩ := paillier t N (by omega) hmod
  obtain ⟨μ, hμ, huniq⟩ := hunique u
  have hplain : plaintext N (u : ZMod (N ^ 2)) = μ := by
    classical
    let h : ∃ μ, IsPlaintext N (u : ZMod (N ^ 2)) μ := ⟨μ, hμ⟩
    simpa only [plaintext, dite_eq_left h] using huniq (Nat.find h) (Nat.find_spec h)
  have he : decExpOne N < 2 ^ (4 * t) := (hexp 1).trans hwidth
  have hval : ((u : ZMod (N ^ 2)) ^ decExpOne N).val = 1 + N * μ :=
    (hdecrypt u μ hμ).2.2
  rw [decodedBit, hplain]
  exact dec_eq_decodeBit_of_product_mod hN ((selected_product_mod t N u he).trans hval)

end LevelledHE.Lib.DecCircuit

end
