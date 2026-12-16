module

public import LevelledHE.Defs.Paillier
public import LevelledHE.Statements.lem_paillier
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.Totient

/-!
# Sanity checks for `Defs/Paillier.lean`

Paper: Preliminaries, "Paillier encryption" and "Bits as half turns". Each definition is checked on
a small instance against the paper's text, next to a plausible wrong variant (a *mutant*) that the
check tells apart from the real definition.

Small instances: `t = 3`, where the primes in `[4, 8)` are `5` and `7`, so `N = 35` is the only
modulus; and `N = 5` (`ℤ_{25}`), small enough to decide plaintexts by enumerating randomizers
(`plaintext` makes sense for every `N`, not only for moduli). The plaintext of a ciphertext with a
non-trivial randomizer, `648 = Enc_35(1)` with `ρ = 2`, separates `IsPlaintext` from the mutant
without a randomizer; the non-unit `0` under `5` separates `EncryptsBit` from the mutant without
the unit clause.
-/

@[expose] public section

namespace LevelledHE.Sanity.Paillier

open LevelledHE

/-! ### `IsModulus` -/

/-- `35 = 5 · 7` is a modulus for `t = 3`. -/
theorem isModulus_3_35 : IsModulus 3 35 :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- The two primes must be distinct: `25 = 5 · 5` is not a modulus. -/
theorem not_isModulus_3_25 : ¬ IsModulus 3 25 := by
  rintro ⟨p, q, hp, hq, hne, h1, h2, h3, h4, h⟩
  norm_num at h1 h2 h3 h4
  interval_cases p <;> interval_cases q <;> omega

/-- The lower end of `[2^(t-1), 2^t)` is enforced: `15 = 3 · 5` is not a modulus for `t = 3`. -/
theorem not_isModulus_3_15 : ¬ IsModulus 3 15 := by
  rintro ⟨p, q, hp, hq, hne, h1, h2, h3, h4, h⟩
  norm_num at h1 h2 h3 h4
  interval_cases p <;> interval_cases q <;> omega

/-- The upper end is enforced: `55 = 5 · 11` is not a modulus for `t = 3`. -/
theorem not_isModulus_3_55 : ¬ IsModulus 3 55 := by
  rintro ⟨p, q, hp, hq, hne, h1, h2, h3, h4, h⟩
  norm_num at h1 h2 h3 h4
  interval_cases p <;> interval_cases q <;> omega

/-- The lower end is inclusive: `6 = 2 · 3` is a modulus for `t = 2`. (The paper fixes `t ≥ 3`;
`IsModulus` itself does not. The Paillier and transition statements that use it assume `t ≥ 3`
(`lem:paillier`) or admissible parameters (`t ≥ 64`), the circuit statements `t ≥ 64`; the exact
unit sampler of `lem:samplers` needs no bound.) -/
theorem isModulus_2_6 : IsModulus 2 6 :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- The paper's consequence `N_* ≤ N < 2^(2t)` of being a modulus (for `t ≥ 1`). -/
theorem nstar_le_of_isModulus {t N : ℕ} (ht : 1 ≤ t) (h : IsModulus t N) :
    Nstar t ≤ N ∧ N < 2 ^ (2 * t) := by
  obtain ⟨p, q, -, -, -, h1, h2, h3, h4, rfl⟩ := h
  have e1 : 2 ^ (2 * t - 2) = 2 ^ (t - 1) * 2 ^ (t - 1) := by
    rw [← pow_add]; congr 1; omega
  have e2 : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [← pow_add]; congr 1; omega
  refine ⟨?_, ?_⟩
  · rw [Nstar, e1]; exact Nat.mul_le_mul h1 h3
  · rw [e2]; exact Nat.mul_lt_mul'' h2 h4

/-- Mutant: `IsModulus` without `p ≠ q`. It accepts `25`, which the real definition rejects. -/
def IsModulusNoDistinct (t N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 ^ (t - 1) ≤ p ∧ p < 2 ^ t ∧
    2 ^ (t - 1) ≤ q ∧ q < 2 ^ t ∧ N = p * q

theorem mutant_isModulusNoDistinct_25 : IsModulusNoDistinct 3 25 :=
  ⟨5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Mutant: a strict lower bound `2^(t-1) < p`. It rejects `6` at `t = 2`. -/
def IsModulusStrictLower (t N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 ^ (t - 1) < p ∧ p < 2 ^ t ∧
    2 ^ (t - 1) < q ∧ q < 2 ^ t ∧ N = p * q

theorem mutant_isModulusStrictLower_6 : ¬ IsModulusStrictLower 2 6 := by
  rintro ⟨p, q, hp, hq, hne, h1, h2, h3, h4, h⟩
  norm_num at h1 h2 h3 h4
  omega

/-! ### `Nstar`, `res` -/

theorem nstar_3 : Nstar 3 = 16 := by decide

theorem nstar_64 : Nstar 64 = 2 ^ 126 := rfl

/-- Mutant: `2^(2t-1)`. -/
def NstarWrong (t : ℕ) : ℕ := 2 ^ (2 * t - 1)

theorem mutant_nstarWrong : NstarWrong 3 ≠ Nstar 3 := by decide

/-- `[μ]_N` lies in `{0, …, N-1}`, also for negative `μ`. -/
theorem res_neg_one : res (-1) 5 = 4 := by decide

theorem res_seven : res 7 5 = 2 := by decide

theorem res_neg_ten : res (-10) 5 = 0 := by decide

/-- Mutant: truncating remainder (`Int.tmod`), which is nonpositive for negative `μ` (negative,
except at multiples of `N`: `(-10).tmod 5 = 0`). -/
def resTmod (μ : ℤ) (N : ℕ) : ℕ := (μ.tmod (N : ℤ)).toNat

theorem mutant_resTmod : resTmod (-1) 5 ≠ res (-1) 5 := by decide

/-! ### `encrypt` and `cleanBitEncrypt` -/

/-- `Enc_35(-1)` with `ρ = 1` is `(1 + 35)^34 = 1 + 34 · 35` modulo `35²`: the plaintext is reduced
modulo `N` first. -/
theorem encrypt_neg_one : encrypt 35 (-1) 1 = 1191 := by decide

theorem encrypt_neg_one_eq : encrypt 35 (-1) 1 = encrypt 35 34 1 := by decide

/-- The randomizer enters as `ρ^N`: `Enc_35(1)` with `ρ = 2` is `36 · 2^35 = 648` modulo `35²`. -/
theorem encrypt_one_two : encrypt 35 1 2 = 648 := by decide

/-- Mutant: the plaintext as `μ.toNat` instead of `[μ]_N` (negative plaintexts become `0`). -/
def encryptToNat (N : ℕ) (μ : ℤ) (ρ : ZMod (N ^ 2)) : ZMod (N ^ 2) :=
  (1 + (N : ZMod (N ^ 2))) ^ μ.toNat * ρ ^ N

theorem mutant_encryptToNat : encryptToNat 35 (-1) 1 ≠ encrypt 35 (-1) 1 := by decide

/-- Mutant: the randomizer as `ρ^2` instead of `ρ^N`. -/
def encryptSquare (N : ℕ) (μ : ℤ) (ρ : ZMod (N ^ 2)) : ZMod (N ^ 2) :=
  (1 + (N : ZMod (N ^ 2))) ^ res μ N * ρ ^ 2

theorem mutant_encryptSquare : encryptSquare 35 1 2 ≠ encrypt 35 1 2 := by decide

/-- The clean bit encryption of `1` under `35` has plaintext `⌊35/2⌋ = 17`. -/
theorem cleanBitEncrypt_true : cleanBitEncrypt 35 true 1 = 596 := by decide

theorem cleanBitEncrypt_false : cleanBitEncrypt 35 false 1 = 1 := by decide

/-- Mutant: `⌈N/2⌉ b` instead of `⌊N/2⌋ b`. -/
def cleanBitEncryptCeil (N : ℕ) (b : Bool) (ρ : ZMod (N ^ 2)) : ZMod (N ^ 2) :=
  encrypt N (if b then (((N + 1) / 2 : ℕ) : ℤ) else 0) ρ

theorem mutant_cleanBitEncryptCeil : cleanBitEncryptCeil 35 true 1 ≠ cleanBitEncrypt 35 true 1 := by
  decide

/-! ### `IsPlaintext` and `plaintext`, at `N = 5` -/

/-- `11 = 6^2` in `ℤ_{25}`, with `ρ = 1`. -/
theorem isPlaintext_5_11_2 : IsPlaintext 5 11 2 :=
  ⟨by norm_num, 1, isUnit_one, by decide⟩

/-- No plaintext smaller than `2` works for `11`, whatever the randomizer (unit or not). -/
theorem not_isPlaintext_5_11_lt (μ : ℕ) (hμ : μ < 2) : ¬ IsPlaintext 5 11 μ := by
  rintro ⟨-, ρ, -, h⟩
  have key : ∀ ρ : ZMod (5 ^ 2), (11 : ZMod (5 ^ 2)) ≠ (1 + 5) ^ 0 * ρ ^ 5 ∧
      (11 : ZMod (5 ^ 2)) ≠ (1 + 5) ^ 1 * ρ ^ 5 := by decide
  interval_cases μ
  · exact (key ρ).1 (by simpa using h)
  · exact (key ρ).2 (by simpa using h)

/-- **The plaintext of `11` under `5` is `2`** (the least `μ`; it is also the only one,
`isPlaintext_5_11_iff`). -/
theorem plaintext_5_11 : plaintext 5 11 = 2 := by
  classical
  have hex : ∃ μ, IsPlaintext 5 11 μ := ⟨2, isPlaintext_5_11_2⟩
  simp only [plaintext, hex, dite_true]
  rw [Nat.find_eq_iff]
  exact ⟨isPlaintext_5_11_2, fun μ hμ => not_isPlaintext_5_11_lt μ hμ⟩

/-- **`2` is the only plaintext of `11` under `5`** (`lem:paillier`(b), uniqueness, on this
instance): no `μ ∈ {0, 1, 3, 4}` works, whatever the randomizer. -/
theorem isPlaintext_5_11_iff (μ : ℕ) : IsPlaintext 5 11 μ ↔ μ = 2 := by
  refine ⟨fun h => ?_, fun h => h ▸ isPlaintext_5_11_2⟩
  obtain ⟨hμ, ρ, -, h⟩ := h
  have key : ∀ μ < 5, μ ≠ 2 → ∀ ρ : ZMod (5 ^ 2),
      (11 : ZMod (5 ^ 2)) ≠ (1 + ((5 : ℕ) : ZMod (5 ^ 2))) ^ μ * ρ ^ 5 := by decide
  by_contra hne
  exact key μ hμ hne ρ h

/-- `0` is not a unit, so it has no plaintext. -/
theorem not_isPlaintext_5_0 (μ : ℕ) : ¬ IsPlaintext 5 0 μ := by
  rintro ⟨-, ρ, hρ, h⟩
  have hu : IsUnit ((1 + ((5 : ℕ) : ZMod (5 ^ 2))) ^ μ * ρ ^ 5) :=
    (IsUnit.pow _ (by decide : IsUnit (1 + ((5 : ℕ) : ZMod (5 ^ 2))))).mul (hρ.pow 5)
  rw [← h] at hu
  have : Fact (1 < 5 ^ 2) := ⟨by norm_num⟩
  exact not_isUnit_zero hu

/-- Mutant: the randomizer need not be a unit. Then `0` has every plaintext (take `ρ = 0`). -/
def IsPlaintextAnyρ (N : ℕ) (c : ZMod (N ^ 2)) (μ : ℕ) : Prop :=
  μ < N ∧ ∃ ρ : ZMod (N ^ 2), c = (1 + (N : ZMod (N ^ 2))) ^ μ * ρ ^ N

theorem mutant_isPlaintextAnyρ : IsPlaintextAnyρ 5 0 3 := ⟨by norm_num, 0, by decide⟩

/-- `1 = 6^5` in `ℤ_{25}`: without `μ < N`, `5` would be a second plaintext of `1`. -/
def IsPlaintextLe (N : ℕ) (c : ZMod (N ^ 2)) (μ : ℕ) : Prop :=
  μ ≤ N ∧ ∃ ρ : ZMod (N ^ 2), IsUnit ρ ∧ c = (1 + (N : ZMod (N ^ 2))) ^ μ * ρ ^ N

theorem mutant_isPlaintextLe : IsPlaintextLe 5 1 5 ∧ ¬ IsPlaintext 5 1 5 :=
  ⟨⟨le_rfl, 1, isUnit_one, by decide⟩, fun h => absurd h.1 (lt_irrefl 5)⟩

/-! ### A ciphertext with a non-trivial randomizer -/

/-- `648 = Enc_35(1)` with `ρ = 2` (`encrypt_one_two`) has the plaintext `1`, with the randomizer
`2`. -/
theorem isPlaintext_35_648_one : IsPlaintext 35 648 1 :=
  ⟨by norm_num, 2, (ZMod.isUnit_iff_coprime 2 (35 ^ 2)).mpr (by norm_num), by
    rw [← encrypt_one_two]; rfl⟩

/-- `648` is not the `35`-th power of a unit modulo `35²`: unit `N`-th powers satisfy
`y^{φ(N)} = 1` (`ρ^{N φ(N)} = ρ^{φ(N²)} = 1`), and `648^{24} = 841` modulo `1225`. So `0` is not a
plaintext of `648`. -/
theorem not_isPlaintext_35_648_zero : ¬ IsPlaintext 35 648 0 := by
  rintro ⟨-, ρ, hρ, h⟩
  have htot : Nat.totient (35 ^ 2) = 840 := by
    rw [show (35 : ℕ) ^ 2 = 5 ^ 2 * 7 ^ 2 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime_pow (by norm_num) (by norm_num),
      Nat.totient_prime_pow (by norm_num) (by norm_num)]
    norm_num
  have h1 : hρ.unit ^ (35 * 24) = 1 := by
    rw [show 35 * 24 = Nat.totient (35 ^ 2) by rw [htot]]
    exact ZMod.pow_totient _
  have h2 : (648 : ZMod (35 ^ 2)) ^ 24 = 1 := by
    have h' : (648 : ZMod (35 ^ 2)) = ((hρ.unit ^ 35 : (ZMod (35 ^ 2))ˣ) : ZMod (35 ^ 2)) := by
      rw [h, Units.val_pow_eq_pow_val, IsUnit.unit_spec]; simp
    rw [h', ← Units.val_pow_eq_pow_val, ← pow_mul, h1, Units.val_one]
  revert h2; decide

/-- **The plaintext of `648 = Enc_35(1)` (randomizer `2`) is `1`.** Every other plaintext checked in
the sanity files is that of a ciphertext with randomizer `1`. -/
theorem plaintext_35_648 : plaintext 35 648 = 1 := by
  classical
  have hex : ∃ μ, IsPlaintext 35 648 μ := ⟨1, isPlaintext_35_648_one⟩
  simp only [plaintext, hex, dite_true]
  rw [Nat.find_eq_iff]
  refine ⟨isPlaintext_35_648_one, fun n hn => ?_⟩
  interval_cases n
  exact not_isPlaintext_35_648_zero

/-- Mutant: `IsPlaintext` without the randomizer, `μ < N ∧ c = (1 + N)^μ`. It agrees with
`IsPlaintext` on every ciphertext with randomizer `1`, such as `11` under `5` and `36`, `1` under
`35`. -/
def IsPlaintextNoRho (N : ℕ) (c : ZMod (N ^ 2)) (μ : ℕ) : Prop :=
  μ < N ∧ c = (1 + (N : ZMod (N ^ 2))) ^ μ

open Classical in
/-- The mutant's plaintext: the least `μ` with `IsPlaintextNoRho`, `0` if there is none. -/
noncomputable def plaintextNoRho (N : ℕ) (c : ZMod (N ^ 2)) : ℕ :=
  if h : ∃ μ, IsPlaintextNoRho N c μ then Nat.find h else 0

/-- **The mutant without a randomizer is told apart by `648`**: no power `(1 + 35)^μ = 1 + 35 μ`
with `μ < 35` is `648`, so the mutant gives the plaintext `0`, while the plaintext of `648` is
`1`. -/
theorem mutant_plaintextNoRho : plaintextNoRho 35 648 = 0 ∧ plaintext 35 648 = 1 := by
  classical
  have hnone : ¬ ∃ μ, IsPlaintextNoRho 35 648 μ := by
    rintro ⟨μ, hμ, h⟩
    have key : ∀ μ < 35, (648 : ZMod (35 ^ 2)) ≠ (1 + ((35 : ℕ) : ZMod (35 ^ 2))) ^ μ := by
      decide
    exact key μ hμ h
  refine ⟨?_, plaintext_35_648⟩
  simp only [plaintextNoRho, hnone, dite_false]

/-! ### `decExp` -/

theorem totient_35 : Nat.totient 35 = 24 := by
  rw [show (35 : ℕ) = 5 * 7 from rfl, Nat.totient_mul (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]

theorem inv_24_mod_35 : ((24 : ℕ) : ZMod 35)⁻¹ = 19 :=
  ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)

/-- `D_35 = φ(35) · [φ(35)^{-1}]_35 = 24 · 19 = 456`. -/
theorem decExpOne_35 : decExpOne 35 = 456 := by
  rw [decExpOne, decExp, totient_35, inv_24_mod_35]
  decide

/-- `D^{(2)}_35 = 24 · [2 · 19]_35 = 24 · 3 = 72`. -/
theorem decExp_35_two : decExp 35 2 = 72 := by
  rw [decExp, totient_35, inv_24_mod_35]
  decide

/-- The paper's two congruences: `D^{(Q)}_N ≡ 0 (mod φ(N))` and `D^{(Q)}_N ≡ Q (mod N)`. -/
theorem decExp_congr : decExp 35 1 % 24 = 0 ∧ decExp 35 1 % 35 = 1 ∧
    decExp 35 2 % 24 = 0 ∧ decExp 35 2 % 35 = 2 := by
  rw [show decExp 35 1 = 456 from decExpOne_35, decExp_35_two]
  decide

/-- Mutant: `φ(N) · [Q φ(N)]_N`, forgetting the inverse. -/
def decExpNoInv (N : ℕ) (Q : ℤ) : ℕ := N.totient * ((Q : ZMod N) * (N.totient : ZMod N)).val

theorem mutant_decExpNoInv : decExpNoInv 35 1 ≠ decExp 35 1 := by
  rw [show decExp 35 1 = 456 from decExpOne_35, decExpNoInv, totient_35]
  decide

/-! ### `distToInt`, `phaseError`, `EncryptsBit` -/

theorem distToInt_seven_tenths : distToInt (7 / 10) = 3 / 10 := by
  norm_num [distToInt, round_eq, abs_of_neg]

theorem distToInt_neg : distToInt (-1 / 5) = 1 / 5 := by
  norm_num [distToInt, round_eq]

theorem distToInt_half : distToInt (1 / 2) = 1 / 2 := by
  norm_num [distToInt, round_eq]

/-- Mutant: the distance to the integer below, `|x - ⌊x⌋|`. -/
noncomputable def distToFloor (x : ℝ) : ℝ := |x - ⌊x⌋|

theorem mutant_distToFloor : distToFloor (7 / 10) ≠ distToInt (7 / 10) := by
  rw [distToInt_seven_tenths]; norm_num [distToFloor]

/-- `11` has plaintext `2` under `5`: phase `2/5`, at distance `1/10` from `1/2`. -/
theorem phaseError_5_11_true : phaseError 5 11 true = 1 / 10 := by
  rw [phaseError, plaintext_5_11]; norm_num [distToInt, round_eq, abs_of_neg]

/-- The half-turn guarantee applies directly to any unit with the designated plaintext. -/
theorem half_turn_of_plaintext (h : Statements.lem_paillier) (t N : ℕ) (ht : 3 ≤ t)
    (hN : IsModulus t N) (c : ZMod (N ^ 2)) (b : Bool) (hu : IsUnit c)
    (hp : plaintext N c = if b then N / 2 else 0) :
    EncryptsBit N c b ((if b then 1 else 0) / (2 * N)) ∧
      phaseError N c b = (if b then 1 else 0) / (2 * N) ∧
      ((if b then 1 else 0) / (2 * N) : ℝ) ≤ 1 / (2 * Nstar t) := by
  obtain ⟨-, -, -, -, -, -, -, he, -⟩ := h t N ht hN
  exact he c b hu hp

/-- `928` is a randomized half-turn under `35`, with the same phase as the representative `596`. -/
theorem randomized_half_turn (h : Statements.lem_paillier) :
    phaseError 35 928 true = 1 / 70 ∧ (928 : ZMod (35 ^ 2)) ≠ cleanBitEncrypt 35 true 1 := by
  classical
  have hu : IsUnit (928 : ZMod (35 ^ 2)) :=
    (ZMod.isUnit_iff_coprime 928 (35 ^ 2)).mpr (by decide)
  have hρ : IsUnit (2 : ZMod (35 ^ 2)) :=
    (ZMod.isUnit_iff_coprime 2 (35 ^ 2)).mpr (by decide)
  have hWitness : IsPlaintext 35 928 17 := ⟨by decide, 2, hρ, by decide⟩
  have hp : plaintext 35 928 = 17 := by
    have hex : ∃ μ, IsPlaintext 35 928 μ := ⟨17, hWitness⟩
    obtain ⟨u, -, hUnique⟩ := (h 3 35 (by decide) isModulus_3_35).2.1 hu.unit
    simp only [IsUnit.unit_spec] at hUnique
    rw [plaintext, dite_eq_left hex]
    exact (hUnique _ (Nat.find_spec hex)).trans (hUnique _ hWitness).symm
  have he := (half_turn_of_plaintext h 3 35 (by decide) isModulus_3_35 928 true hu hp).2.1
  refine ⟨?_, by decide⟩
  norm_num at he ⊢
  exact he

theorem phaseError_5_11_false : phaseError 5 11 false = 2 / 5 := by
  rw [phaseError, plaintext_5_11]; norm_num [distToInt, round_eq]

theorem encryptsBit_5_11 : EncryptsBit 5 11 true (1 / 10) ∧ ¬ EncryptsBit 5 11 false (1 / 4) := by
  refine ⟨⟨by decide, phaseError_5_11_true.le⟩, fun h => ?_⟩
  have := h.2; rw [phaseError_5_11_false] at this; norm_num at this

/-- `0` has no plaintext under `5` (`not_isPlaintext_5_0`), so `plaintext 5 0` is the default `0`. -/
theorem plaintext_5_0 : plaintext 5 0 = 0 := by
  classical
  have hne : ¬ ∃ μ, IsPlaintext 5 0 μ := fun ⟨μ, h⟩ => not_isPlaintext_5_0 μ h
  simp only [plaintext, hne, dite_false]

/-- The phase error of `0` for the bit `0` is `0` (its default plaintext `0` has phase `0`). -/
theorem phaseError_5_0 : phaseError 5 0 false = 0 := by
  simp [phaseError, plaintext_5_0, distToInt]

/-- **A non-unit encrypts no bit**: `0` is not a unit modulo `25`, so it does not encrypt `0` even
with the bound `E = 1` (every phase error is at most `1/2`, and `E` itself has no upper limit in
`EncryptsBit`), although its phase error is `0` (`phaseError_5_0`). -/
theorem not_encryptsBit_5_0 : ¬ EncryptsBit 5 0 false 1 := fun h => by
  have : Fact (1 < 5 ^ 2) := ⟨by norm_num⟩
  exact not_isUnit_zero h.1

/-- Mutant: `EncryptsBit` without the clause that `c` is a unit. -/
def EncryptsBitNoUnit (N : ℕ) (c : ZMod (N ^ 2)) (b : Bool) (E : ℝ) : Prop :=
  phaseError N c b ≤ E

/-- **The mutant without `IsUnit` is told apart by `0`**: it accepts `0` as an encryption of `0`
(with phase error `0`, so with any bound `E ≥ 0`), which `EncryptsBit` rejects. The other checks
of `EncryptsBit` are on units, where the two agree. -/
theorem mutant_encryptsBitNoUnit : EncryptsBitNoUnit 5 0 false 0 ∧
    EncryptsBitNoUnit 5 0 false 1 ∧ ¬ EncryptsBit 5 0 false 1 :=
  ⟨phaseError_5_0.le, by rw [EncryptsBitNoUnit, phaseError_5_0]; norm_num, not_encryptsBit_5_0⟩

/-- Mutant: phase error measured against `b` instead of `b/2` (bits as full turns). -/
noncomputable def phaseErrorFullTurn (N : ℕ) (c : ZMod (N ^ 2)) (b : Bool) : ℝ :=
  distToInt ((plaintext N c : ℝ) / N - (if b then 1 else 0))

theorem mutant_phaseErrorFullTurn : phaseErrorFullTurn 5 11 true ≠ phaseError 5 11 true := by
  rw [phaseError_5_11_true, phaseErrorFullTurn, plaintext_5_11]
  norm_num [distToInt, round_eq]

/-! ### `decodeBit` and `decodedBit` -/

/-- At `N = 35`: `⌈35/4⌉ = 9` and `⌊105/4⌋ = 26`. -/
theorem decodeBit_35 : decodeBit 35 8 = false ∧ decodeBit 35 9 = true ∧ decodeBit 35 26 = true ∧
    decodeBit 35 27 = false ∧ decodeBit 35 0 = false ∧ decodeBit 35 17 = true := by decide

/-- `lem:paillier`(e), on all plaintexts under `35`: a phase within less than `1/4` of `b/2`
(`N < 4μ < 3N` for `b = 1`; `4μ < N` or `4μ > 3N` for `b = 0`) decodes to `b`. -/
theorem decodeBit_35_of_phase : ∀ μ < 35,
    (35 < 4 * μ ∧ 4 * μ < 3 * 35 → decodeBit 35 μ = true) ∧
    (4 * μ < 35 ∨ 3 * 35 < 4 * μ → decodeBit 35 μ = false) := by decide

/-- Mutant: `⌊N/4⌋` as the lower bound. It decodes `8` (phase `8/35 < 1/4`) as `1`. -/
def decodeBitFloor (N μ : ℕ) : Bool := decide (N / 4 ≤ μ ∧ μ ≤ 3 * N / 4)

theorem mutant_decodeBitFloor : decodeBitFloor 35 8 ≠ decodeBit 35 8 := by decide

/-- Mutant: `⌈3N/4⌉` as the upper bound. It decodes `27` (phase `27/35 > 3/4`) as `1`. -/
def decodeBitCeil (N μ : ℕ) : Bool := decide ((N + 3) / 4 ≤ μ ∧ μ ≤ (3 * N + 3) / 4)

theorem mutant_decodeBitCeil : decodeBitCeil 35 27 ≠ decodeBit 35 27 := by decide

/-- Mutant: strict inequalities. It decodes `9` (phase `9/35 > 1/4`) as `0`. -/
def decodeBitStrict (N μ : ℕ) : Bool := decide ((N + 3) / 4 < μ ∧ μ < 3 * N / 4)

theorem mutant_decodeBitStrict : decodeBitStrict 35 9 ≠ decodeBit 35 9 := by decide

theorem decodedBit_5_11 : decodedBit 5 11 = true := by
  rw [decodedBit, plaintext_5_11]; decide

end LevelledHE.Sanity.Paillier

end
