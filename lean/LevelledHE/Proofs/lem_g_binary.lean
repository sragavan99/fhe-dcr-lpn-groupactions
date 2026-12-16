module

public import LevelledHE.Statements.lem_g_binary
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section

namespace LevelledHE

open G

private theorem degree_le_coeff_mul {σ : Type} {p q : Polynomial (MvPolynomial σ (ZMod 2))}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ n)
    (hq : ∀ n, (q.coeff n).totalDegree ≤ n) (n : ℕ) :
    ((p * q).coeff n).totalDegree ≤ n := by
  rw [Polynomial.coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  rw [Finset.mem_antidiagonal] at hi
  exact (MvPolynomial.totalDegree_mul _ _).trans (hi ▸ Nat.add_le_add (hp i.1) (hq i.2))

private theorem degree_le_coeff_prod {σ ι : Type} (s : Finset ι)
    (p : ι → Polynomial (MvPolynomial σ (ZMod 2)))
    (hp : ∀ i ∈ s, ∀ n, ((p i).coeff n).totalDegree ≤ n) (n : ℕ) :
    ((∏ i ∈ s, p i).coeff n).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    split <;> simp only [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_zero, Nat.zero_le]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact degree_le_coeff_mul (hp i (Finset.mem_insert_self _ _))
      (fun m => ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)) m) n

private theorem choose_pow_two_parity (j n : ℕ) :
    (n.choose (2 ^ j) : ZMod 2) = if n.testBit j then 1 else 0 := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, Nat.choose_one_right, ← ZMod.natCast_mod n 2]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h, Nat.mod_two_eq_zero_iff_testBit_zero.mp h]
    · simp [h, Nat.mod_two_eq_one_iff_testBit_zero.mp h]
  | succ j ih =>
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := 2 ^ (j + 1))
    rw [pow_succ, Nat.mul_mod_left, Nat.mul_div_left _ (by decide : 0 < 2),
      Nat.choose_zero_right, one_mul] at h
    have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    rwa [ih (n / 2), Nat.testBit_div_two] at hz

private theorem gridMSB_nat_pow (j n : ℕ) :
    gridMSB (2 ^ (j + 1)) (n : ℤ) = n.testBit j := by
  rw [gridMSB, Nat.testBit_eq_decide_div_mod_eq]
  congr 1
  unfold res
  rw [← Int.natCast_emod, Int.toNat_natCast]
  rw [pow_succ]
  have hpos : 0 < 2 ^ j := by positivity
  have hlt := Nat.mod_lt n (show 0 < 2 ^ j * 2 by positivity)
  have hd : (n % (2 ^ j * 2)) / 2 ^ j = n / 2 ^ j % 2 := by
    exact Nat.mod_mul_right_div_self n (2 ^ j) 2
  have hu : n % (2 ^ j * 2) / 2 ^ j < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa only [mul_comm 2] using hlt)
  apply propext
  rw [← hd]
  constructor
  · intro h
    have hl : 1 ≤ n % (2 ^ j * 2) / 2 ^ j := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    omega
  · intro h
    have hl := (Nat.le_div_iff_mul_le hpos).mp (show 1 ≤ n % (2 ^ j * 2) / 2 ^ j by omega)
    omega

theorem lem_g_binary : Statements.lem_g_binary := by
  intro K _ bits offset hbits _
  classical
  dsimp only [binaryTopPolynomial]
  constructor
  · apply degree_le_coeff_mul
    · intro n
      rw [Polynomial.coeff_one_add_X_pow, ← MvPolynomial.C_eq_natCast]
      simp only [MvPolynomial.totalDegree_C, Nat.zero_le]
    · intro n
      apply degree_le_coeff_prod
      intro k _ m
      apply degree_le_coeff_prod
      intro t _ l
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.coeff_one]
        split <;> simp only [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_zero, Nat.zero_le]
      · split
        next he => rw [MvPolynomial.totalDegree_X, he]; exact Nat.one_le_two_pow
        · simp
  · intro value
    let ev := MvPolynomial.eval (R := ZMod 2) (fun v : K × Fin bits => if value v then 1 else 0)
    have hfac (k : K) (t : Fin bits) :
        Polynomial.map ev
          (1 + Polynomial.C (MvPolynomial.X (k, t)) * Polynomial.X ^ (2 ^ (t.val))) =
            (1 + Polynomial.X) ^ (2 ^ t.val * P2.bitNat (value (k, t))) := by
      cases h : value (k, t)
      · simp [ev, h, P2.bitNat]
      · simp [ev, h, P2.bitNat, add_pow_char_pow (p := 2)]
    change ev ((_ : Polynomial (MvPolynomial (K × Fin bits) (ZMod 2))).coeff _) = _
    rw [← Polynomial.coeff_map]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_prod]
    simp_rw [Polynomial.map_prod, hfac, Finset.prod_pow_eq_pow_sum, ← pow_add]
    rw [Polynomial.coeff_one_add_X_pow]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bits ≠ 0)
    rw [show (2 : ℕ) ^ (j + 1) / 2 = 2 ^ j by rw [pow_succ]; exact Nat.mul_div_cancel _ (by decide)]
    rw [choose_pow_two_parity, gridMSB_nat_pow]

end LevelledHE

end
