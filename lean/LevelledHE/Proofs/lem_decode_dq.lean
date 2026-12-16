module

public import LevelledHE.Statements.lem_decode_dq
public import LevelledHE.Proofs.lem_paillier
public import LevelledHE.Lib.DecCircuit.Correctness
public import LevelledHE.Lib.Decoder.Arithmetic
public import LevelledHE.Lib.Paillier.Algebra
public import LevelledHE.Sanity.Params
public import Mathlib.Data.Nat.GCD.BigOperators

/-! The adjusted Paillier decryption in `lem:decode-dq`. -/

@[expose] public section

namespace LevelledHE

open scoped BigOperators

private theorem crtPrime_prime_and_lt {α θ δ' : ℚ} {lam P : ℕ}
    (ht : 64 ≤ (params α θ δ' lam).t)
    (hP : P ∈ (params α θ δ' lam).toTransitionParams.P) :
    P.Prime ∧ P < (params α θ δ' lam).Kstar := by
  let p := params α θ δ' lam
  have hlist : P ∈ p.Plist := List.mem_toFinset.mp hP
  rw [Sanity.Params.Plist_eq] at hlist
  have hm := (Sanity.Params.takeUntilProductExceeds_prefix _ _).subset hlist
  refine ⟨of_decide_eq_true (List.mem_filter.mp hm).2, ?_⟩
  have hP_lt := (List.mem_range'_1.mp (List.mem_filter.mp hm).1).2
  change P < p.y + p.y at hP_lt
  have ht' : 64 ≤ p.t := ht
  have hlarge : 1 < 4096 * p.t ^ 2 := by
    have hpow : 0 < p.t ^ 2 := pow_pos (show 0 < p.t by omega) _
    omega
  have hy : p.y < 8192 * p.t ^ 2 := by
    rw [Sanity.Params.y_eq]
    let e := Nat.clog 2 (4096 * p.t ^ 2)
    have he : 0 < e := Nat.clog_pos (by decide) hlarge
    have hb : 2 ^ (e - 1) < 4096 * p.t ^ 2 := Nat.pow_pred_clog_lt_self 2 hlarge
    change 2 ^ e < 8192 * p.t ^ 2
    calc
      2 ^ e = 2 ^ (e - 1) * 2 := by
        nth_rw 1 [show e = (e - 1) + 1 by omega]
        rw [pow_succ]
      _ < (4096 * p.t ^ 2) * 2 := Nat.mul_lt_mul_of_pos_right hb (by decide)
      _ = 8192 * p.t ^ 2 := by ring
  rw [Sanity.Params.Kstar_eq]
  change P < 2 ^ 14 * p.t ^ 2
  omega

private theorem crtProduct_coprime_of_tests {α θ δ' : ℚ} {lam N : ℕ}
    (h : SetupTests α θ δ' lam) (hN : IsModulus (params α θ δ' lam).t N) :
    (params α θ δ' lam).toTransitionParams.Q.Coprime N := by
  obtain ⟨p, q, hp, hq, _, hlo, _, hlo', _, rfl⟩ := hN
  refine Nat.coprime_prod_left_iff.mpr fun P hP => ?_
  obtain ⟨hprime, hlt⟩ := crtPrime_prime_and_lt h.t_ge hP
  exact (Nat.coprime_primes hprime hp).mpr (ne_of_lt (hlt.trans (h.Kstar_lt.trans_le hlo))) |>.mul_right
    ((Nat.coprime_primes hprime hq).mpr (ne_of_lt (hlt.trans (h.Kstar_lt.trans_le hlo'))))

private theorem dec_of_modEq {t N μ : ℕ} {cs : List ℕ} {x : Fin (4 * t) → Bool}
    (hN : 0 < N) (h : selectedProduct t cs x % N ^ 2 = 1 + N * μ) :
    dec t N cs x = decodeBit N μ := by
  unfold dec decodeBit
  rw [h]
  have hmul (a b : ℕ) : (1 + N * a ≤ 1 + N * b) ↔ a ≤ b :=
    ⟨fun hab => Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hab) hN,
      fun hab => Nat.add_le_add_left (Nat.mul_le_mul_left N hab) 1⟩
  simp only [hmul]

theorem lem_decode_dq : Statements.lem_decode_dq := by
  intro α θ δ' lam htests
  dsimp only
  intro key hkey c
  let π := (params α θ δ' lam).toTransitionParams
  let N := key.pub.N
  let c' := closedDecodeOperand N π.Q c
  let cs := closedDecodePowers π.t N π.Q c
  let x := exponentBits π N
  have hNmod : IsModulus π.t N := hkey.1.modulus
  have ht : 3 ≤ π.t := by have := htests.t_ge; change 3 ≤ (params α θ δ' lam).t; omega
  have hN : 1 < N := (Lib.Paillier.one_lt_and_odd_of_isModulus ht hNmod).1
  let : NeZero N := ⟨by omega⟩
  let : NeZero (N ^ 2) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  have hQ : π.Q.Coprime N := crtProduct_coprime_of_tests htests hNmod
  have hList : IsDecList π.t N cs := by
    refine ⟨List.length_ofFn, ?_⟩
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact ZMod.val_lt _
  refine ⟨hList, ?_⟩
  intro μ hu hμ
  have hcop := Lib.Paillier.coprime_totient_of_isModulus ht hNmod
  obtain ⟨_, _, _, hExp, hSquare, _⟩ := lem_paillier π.t N ht hNmod
  let k := ((π.Q : ZMod N)⁻¹).val
  let u := hu.unit
  have hu' : (u : ZMod (N ^ 2)) = c := hu.unit_spec
  let adj := u ^ k
  have hadj : (adj : ZMod (N ^ 2)) = c' := by
    simp only [adj, Units.val_pow_eq_pow_val, hu', c', closedDecodeOperand, k]
  have hμUnit : IsPlaintext N u μ := by rwa [hu']
  have hμAdj : IsPlaintext N adj (res ((k : ℤ) * μ) N) := by
    simpa only [adj, zpow_natCast] using Lib.Paillier.isPlaintext_zpow hcop hμUnit (k : ℤ)
  have hres : res ((π.Q : ℤ) * res ((k : ℤ) * μ) N) N = μ := by
    simp only [Lib.Paillier.res_eq_val, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← mul_assoc, ZMod.mul_val_inv hQ, one_mul, ZMod.val_natCast_of_lt hμ.1]
  have hdecrypt : (c' ^ decExp N π.Q).val = 1 + N * μ := by
    have h := Lib.Paillier.pow_decExp_eq_one_add_mul_res hcop hμAdj (π.Q : ℤ)
    rw [hres, Units.val_pow_eq_pow_val, hadj] at h
    rw [h, mul_comm (N : ZMod (N ^ 2)), ZMod.val_one_add_natCast_mul hN,
      Nat.mod_eq_of_lt hμ.1, mul_comm μ N]
  have hXmod : selectedProduct π.t cs x % N ^ 2 = 1 + N * μ := by
    exact (Lib.DecCircuit.selected_product_mod π.t N c' ((hExp π.Q).trans hSquare)).trans hdecrypt
  have hget (i : Fin (4 * π.t)) : cs.getD i 0 = (c' ^ (2 ^ (i : ℕ))).val := by
    simp only [cs, closedDecodePowers, c', List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      Fin.isLt, dite_true, Option.getD_some, squarings]
  have hnontrivial : 1 < N ^ 2 := one_lt_pow₀ hN (by decide)
  let : Fact (1 < N ^ 2) := ⟨hnontrivial⟩
  have hpos (i : Fin (4 * π.t)) : 0 < cs.getD i 0 ^ (x i).toNat := by
    rw [hget]
    have hi := ((adj.isUnit).pow (2 ^ (i : ℕ))).ne_zero
    rw [hadj] at hi
    exact pow_pos (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hi)) _
  have hsmall (i : Fin (4 * π.t)) : cs.getD i 0 ^ (x i).toNat < 2 ^ (4 * π.t) :=
    Lib.Decoder.selected_factor_lt (by omega) hNmod hList x i
  have hXlt : selectedProduct π.t cs x < 2 ^ (16 * π.t ^ 2) := by
    unfold selectedProduct
    calc
      (∏ i : Fin (4 * π.t), cs.getD i 0 ^ (x i).toNat) <
          ∏ _ : Fin (4 * π.t), (2 : ℕ) ^ (4 * π.t) := by
        exact Finset.prod_lt_prod_of_nonempty₀
          (fun i _ => hpos i) (fun i _ => hsmall i)
          ⟨(⟨0, by omega⟩ : Fin (4 * π.t)), Finset.mem_univ _⟩
      _ = 2 ^ (16 * π.t ^ 2) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        congr 1
        ring
  have hplain : plaintext N (c : ZMod (N ^ 2)) = μ := by
    rw [← hu']
    exact Lib.Paillier.plaintext_eq_of_isPlaintext hcop hμUnit
  refine ⟨Finset.prod_pos (fun i _ => hpos i), hXlt, ?_, ?_⟩
  · change selectedProduct π.t cs x % N ^ 2 = (1 + N * μ) % N ^ 2
    rw [hXmod]
    exact (Nat.mod_eq_of_lt (show 1 + N * μ < N ^ 2 by
      have h := Nat.mul_le_mul_left N (show μ + 1 ≤ N from hμ.1)
      rw [Nat.mul_add, Nat.mul_one, ← sq] at h
      omega)).symm
  · rw [decodedBit, hplain]
    exact dec_of_modEq (by omega) hXmod

end LevelledHE

end
