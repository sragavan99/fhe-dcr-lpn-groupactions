module

public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Paillier encryption with the base `1 + N`

Definitions used by `lem:paillier` (paper-v2 p1_setup.tex at f8b6d4a6).

Fix an integer `t ≥ 3`. A *modulus* is `N = p q` for distinct primes `p, q ∈ [2^(t-1), 2^t)`.
Ciphertexts are elements of `ZMod (N ^ 2)`; the units among them are the paper's `ℤ_{N²}^*`.
- `encrypt N μ ρ` is `Enc_N(μ) = [(1 + N)^{[μ]_N} ρ^N]_{N²}` for the randomizer `ρ`.
- `IsPlaintext N c μ`: `μ ∈ {0, …, N-1}` and `c = (1 + N)^μ ρ^N` for some unit `ρ`; `plaintext N c`
  is the least such `μ` (`0` if there is none). The paper calls `μ` "the plaintext of `c`" after
  showing that a unit has exactly one (`lem:paillier`(b)).
- `decExp N Q` is `D^{(Q)}_N = φ(N) · [Q φ(N)^{-1}]_N`, and `D_N = decExp N 1`.
- A unit *encrypts the bit `b` with phase error at most `E`* if `‖μ/N - b/2‖_{ℝ/ℤ} ≤ E`.
- The *decoded bit* of `c` is `1` exactly when `⌈N/4⌉ ≤ μ ≤ ⌊3N/4⌋`.
-/

@[expose] public section

namespace LevelledHE

/-- `N` is a **modulus** for `t`: `N = p q` with `p ≠ q` primes in `[2^(t-1), 2^t)`. The paper
first fixes "an integer `t ≥ 3`"; here `t ≥ 3` is not part of the predicate. The Paillier and
transition statements that use it assume it (`lem:paillier` assumes `3 ≤ t`, and `lem:checksum` and
`lem:recurrence` take admissible parameters, so `t ≥ 64`), as do `lem:decoder`, `lem:dec-circuit`
and `IsLaneCircuitGenerator` (`64 ≤ t`). `TransitionKey.Valid` does not: it has no admissibility
field, and asks `IsModulus π.t` of both moduli at whatever `t` the parameters carry (the gate 1
delta external audit, group 1, example 5, gives a valid key at `t = 2` with `N = N' = 6`); a
statement about valid keys that needs `t ≥ 64` (or `t ≥ 3`) supplies the admissibility of the
parameters (`TransitionParams.Admissible`) as a separate hypothesis (same audit, finding 5). One
statement uses `IsModulus t N` with no bound on `t`: `lem:samplers`, the exact law of the unit
sampler, which needs none. For `t ≤ 2` the predicate admits even moduli such as `6 = 2·3` at
`t = 2`. -/
def IsModulus (t N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 ^ (t - 1) ≤ p ∧ p < 2 ^ t ∧
    2 ^ (t - 1) ≤ q ∧ q < 2 ^ t ∧ N = p * q

/-- `N_* = 2^(2t-2)`, the lower bound on every modulus for `t`. -/
def Nstar (t : ℕ) : ℕ := 2 ^ (2 * t - 2)

/-- The residue `[μ]_N ∈ {0, …, N-1}` of an integer. -/
def res (μ : ℤ) (N : ℕ) : ℕ := (μ % (N : ℤ)).toNat

/-- **Paillier encryption with the base `1 + N`**: `Enc_N(μ) = [(1 + N)^{[μ]_N} ρ^N]_{N²}`, for a
given randomizer `ρ`; the law of `ρ` is the caller's. In the paper's definition ("Paillier
encryption") `ρ` is uniform in `ℤ_{N²}^*` (an ideal draw); the implemented scheme draws it with the
capped unit sampler (`Defs/Samplers.lean`, `drawUnit`), which is uniform on the units conditioned on
success and returns `1` if the sampler is exhausted. -/
def encrypt (N : ℕ) (μ : ℤ) (ρ : ZMod (N ^ 2)) : ZMod (N ^ 2) :=
  (1 + (N : ZMod (N ^ 2))) ^ res μ N * ρ ^ N

/-- `μ` is **a plaintext of `c`** under `N`: `0 ≤ μ < N` and `c = (1 + N)^μ ρ^N` in `ℤ_{N²}` for some
unit `ρ`. -/
def IsPlaintext (N : ℕ) (c : ZMod (N ^ 2)) (μ : ℕ) : Prop :=
  μ < N ∧ ∃ ρ : ZMod (N ^ 2), IsUnit ρ ∧ c = (1 + (N : ZMod (N ^ 2))) ^ μ * ρ ^ N

open Classical in
/-- **The plaintext of `c`**: the least `μ` with `IsPlaintext N c μ`, and `0` if there is none. For a
unit there is exactly one (`lem:paillier`(b)). -/
noncomputable def plaintext (N : ℕ) (c : ZMod (N ^ 2)) : ℕ :=
  if h : ∃ μ, IsPlaintext N c μ then Nat.find h else 0

/-- **The decryption exponent** `D^{(Q)}_N = φ(N) · [Q φ(N)^{-1}]_N`, for an integer `Q`. -/
def decExp (N : ℕ) (Q : ℤ) : ℕ :=
  N.totient * ((Q : ZMod N) * ((N.totient : ZMod N))⁻¹).val

/-- `D_N = D^{(1)}_N`. -/
def decExpOne (N : ℕ) : ℕ := decExp N 1

/-- The distance `‖x‖_{ℝ/ℤ}` of a real number to the nearest integer. -/
noncomputable def distToInt (x : ℝ) : ℝ := |x - round x|

/-- The phase error of `c` for the bit `b`: `‖μ/N - b/2‖_{ℝ/ℤ}`, where `μ` is the plaintext of `c`. -/
noncomputable def phaseError (N : ℕ) (c : ZMod (N ^ 2)) (b : Bool) : ℝ :=
  distToInt ((plaintext N c : ℝ) / N - (if b then 1 / 2 else 0))

/-- `c` **encrypts the bit `b` with phase error at most `E`**: `c` is a unit and
`‖μ/N - b/2‖_{ℝ/ℤ} ≤ E` for its plaintext `μ`. (The paper says this of units only.) -/
def EncryptsBit (N : ℕ) (c : ZMod (N ^ 2)) (b : Bool) (E : ℝ) : Prop :=
  IsUnit c ∧ phaseError N c b ≤ E

/-- The **clean bit encryption** of `b` with randomizer `ρ`: `Enc_N(⌊N/2⌋ b)`. -/
def cleanBitEncrypt (N : ℕ) (b : Bool) (ρ : ZMod (N ^ 2)) : ZMod (N ^ 2) :=
  encrypt N (if b then ((N / 2 : ℕ) : ℤ) else 0) ρ

/-- The **decoded bit** of a plaintext `μ`: `1` if `⌈N/4⌉ ≤ μ ≤ ⌊3N/4⌋`, else `0`. -/
def decodeBit (N μ : ℕ) : Bool := decide ((N + 3) / 4 ≤ μ ∧ μ ≤ 3 * N / 4)

/-- The **decoded bit** of `c`: that of its plaintext. -/
noncomputable def decodedBit (N : ℕ) (c : ZMod (N ^ 2)) : Bool := decodeBit N (plaintext N c)

end LevelledHE

end
