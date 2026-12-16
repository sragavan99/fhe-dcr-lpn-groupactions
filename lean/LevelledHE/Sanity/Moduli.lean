module

public import LevelledHE.Defs.Paillier
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.NormNum.Prime

/-!
# Sanity: moduli exist at `t = 64` and `t = 128`

Every hypothesis set of the form `64 ≤ t ∧ IsModulus t N` (`lem:decoder`, `lem:dec-circuit`,
`IsLaneCircuitGenerator`) and the modulus hypothesis of `lem:recurrence` at `t = 128` are
satisfiable: this file exhibits `IsModulus 64 N` and `IsModulus 128 N'`, with Lucas–Pratt primality
certificates checked by kernel reduction (`decide +kernel`, no extra axiom). Each certificate gives
`p − 1` as a product of small primes and a witness `a` of order `p − 1` modulo `p`
(Mathlib's `lucas_primality`); the powers are computed by repeated exponentiation with small
exponents. The certificates were found by the gate 1a pre-pass (round 2, group 4).
-/

@[expose] public section

namespace LevelledHE.Sanity.Moduli

open LevelledHE

/-- `a^(∏ l) mod p` as a fold of small powers. -/
theorem powChain (a p : ℕ) (l : List ℕ) :
    a ^ l.prod % p = l.foldr (fun q x => x ^ q % p) (a % p) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.prod_cons, List.foldr_cons]
    rw [← ih, mul_comm, pow_mul, Nat.pow_mod]

theorem zmod_pow_eq_one_iff (p a n : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ n = 1) ↔ a ^ n % p = 1 := by
  have : ((a : ZMod p) ^ n) = ((a ^ n : ℕ) : ZMod p) := by push_cast; rfl
  rw [this, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by simp, ZMod.natCast_eq_natCast_iff']
  rw [Nat.one_mod_eq_one.mpr (by omega)]

theorem mem_of_dvd_prod {q : ℕ} (hq : q.Prime) (l : List ℕ) (hl : ∀ r ∈ l, r.Prime)
    (h : q ∣ l.prod) : q ∈ l := by
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hl r hr)).1 hqr]

theorem div_prod_erase {q : ℕ} {l : List ℕ} (hq : 0 < q) (h : q ∈ l) :
    l.prod / q = (l.erase q).prod := by
  rw [← List.prod_erase h, Nat.mul_div_cancel_left _ hq]

/-- **A Lucas–Pratt certificate:** `p − 1 = ∏ l` with every entry of `l` prime, and `a` of
order `p − 1` modulo `p`, give `p` prime. -/
theorem prime_of_cert (p a : ℕ) (l : List ℕ) (hp : 1 < p) (hl : p - 1 = l.prod)
    (hprime : ∀ r ∈ l, r.Prime)
    (h1 : l.foldr (fun q x => x ^ q % p) (a % p) = 1)
    (h2 : ∀ q ∈ l, (l.erase q).foldr (fun q x => x ^ q % p) (a % p) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [zmod_pow_eq_one_iff _ _ _ hp, hl, powChain, h1]
  · intro q hq hqd
    rw [hl] at hqd ⊢
    have hmem := mem_of_dvd_prod hq l hprime hqd
    rw [Ne, zmod_pow_eq_one_iff _ _ _ hp, div_prod_erase hq.pos hmem, powChain]
    exact h2 q hmem

/-- Two primes in `[2^63, 2^64)`. -/
def p₁ : ℕ := 17040676939408246021
def p₂ : ℕ := 11119926435445370677

theorem prime_p₁ : p₁.Prime :=
  prime_of_cert p₁ 10 [2, 2, 3, 5, 13, 13, 19, 31, 71, 89, 131, 137, 139, 181] (by decide +kernel)
    (by decide +kernel) (by intro r hr; fin_cases hr <;> norm_num) (by decide +kernel)
    (by decide +kernel)

theorem prime_p₂ : p₂.Prime :=
  prime_of_cert p₂ 5 [2, 2, 3, 7, 17, 29, 61, 73, 101, 127, 151, 163, 191] (by decide +kernel)
    (by decide +kernel) (by intro r hr; fin_cases hr <;> norm_num) (by decide +kernel)
    (by decide +kernel)

/-- **A modulus for `t = 64` exists.** -/
theorem isModulus_64 : IsModulus 64 (p₁ * p₂) :=
  ⟨p₁, p₂, prime_p₁, prime_p₂, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, rfl⟩

/-- Two primes in `[2^127, 2^128)`. -/
def q₁ : ℕ := 301843136463936860877311352439862360957
def q₂ : ℕ := 216793490113737135061780417821878267309

theorem prime_q₁ : q₁.Prime :=
  prime_of_cert q₁ 14
    [2, 2, 11, 13, 19, 29, 37, 41, 41, 59, 127, 139, 181, 227, 239, 281, 311, 317, 367, 373, 397]
    (by decide +kernel) (by decide +kernel) (by intro r hr; fin_cases hr <;> norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_q₂ : q₂.Prime :=
  prime_of_cert q₂ 2
    [2, 2, 11, 11, 19, 29, 31, 43, 59, 103, 127, 179, 179, 191, 227, 229, 241, 283, 307, 313, 379]
    (by decide +kernel) (by decide +kernel) (by intro r hr; fin_cases hr <;> norm_num)
    (by decide +kernel) (by decide +kernel)

/-- **A modulus for `t = 128` exists.** -/
theorem isModulus_128 : IsModulus 128 (q₁ * q₂) :=
  ⟨q₁, q₂, prime_q₁, prime_q₂, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, rfl⟩

end LevelledHE.Sanity.Moduli

end
