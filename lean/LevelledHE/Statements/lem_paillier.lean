module

public import LevelledHE.Defs.Paillier

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE

/-- `lem:paillier` (paper-v2 p1_setup.tex at f8b6d4a6).
Let `N = pq` be a modulus (for some `t ≥ 3`). (a) `gcd(N, φ(N)) = 1`.
(b) Every unit `c ∈ ℤ_{N²}^*` is `(1+N)^μ ρ^N` for some unit `ρ` and exactly one `μ ∈ ℤ_N`.
(c) For a unit `c` with plaintext `μ` and every integer `D` divisible by `φ(N)`,
`c^D = 1 + N[Dμ]_N`; in particular `c^{D^{(Q)}_N} = 1 + N[Qμ]_N` for every integer `Q`, and
`[c^{D_N}]_{N²} = 1 + Nμ`; moreover `0 ≤ D^{(Q)}_N < N² < 2^{4t}`. (d) For units `c, ĉ` with
plaintexts `μ, μ̂` and an integer `ψ`, `cĉ` and `c^ψ` are units with plaintexts `[μ+μ̂]_N` and
`[ψμ]_N`, and `c^{[ψ]_N}` has the same plaintext as `c^ψ`; `Enc_N(μ)` has plaintext `[μ]_N`.
(e) Every unit with plaintext `⌊N/2⌋ b` encrypts `b` with phase error `b/(2N) ≤ 1/(2N_*)`.
A unit that encrypts `b` with phase error less than `1/4` has decoded bit `b`. -/
def lem_paillier : Prop :=
  ∀ t N : ℕ, 3 ≤ t → IsModulus t N →
    -- (a)
    Nat.Coprime N N.totient ∧
    -- (b)
    (∀ c : (ZMod (N ^ 2))ˣ, ∃! μ : ℕ, IsPlaintext N c μ) ∧
    -- (c)
    (∀ (c : (ZMod (N ^ 2))ˣ) (μ : ℕ), IsPlaintext N c μ →
      (∀ D : ℤ, (N.totient : ℤ) ∣ D →
        ((c ^ D : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) =
          1 + (N : ZMod (N ^ 2)) * (res (D * μ) N : ZMod (N ^ 2))) ∧
      (∀ Q : ℤ, ((c ^ decExp N Q : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) =
          1 + (N : ZMod (N ^ 2)) * (res (Q * μ) N : ZMod (N ^ 2))) ∧
      ((c ^ decExpOne N : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)).val = 1 + N * μ) ∧
    (∀ Q : ℤ, decExp N Q < N ^ 2) ∧ N ^ 2 < 2 ^ (4 * t) ∧
    -- (d)
    (∀ (c ĉ : (ZMod (N ^ 2))ˣ) (μ μ' : ℕ), IsPlaintext N c μ → IsPlaintext N ĉ μ' →
      IsPlaintext N (c * ĉ : (ZMod (N ^ 2))ˣ) ((μ + μ') % N) ∧
      ∀ ψ : ℤ, IsPlaintext N (c ^ ψ : (ZMod (N ^ 2))ˣ) (res (ψ * μ) N) ∧
        plaintext N (c ^ res ψ N : (ZMod (N ^ 2))ˣ) = plaintext N (c ^ ψ : (ZMod (N ^ 2))ˣ)) ∧
    (∀ (μ : ℤ) (ρ : ZMod (N ^ 2)), IsUnit ρ → IsPlaintext N (encrypt N μ ρ) (res μ N)) ∧
    -- (e)
    (∀ (c : ZMod (N ^ 2)) (b : Bool), IsUnit c → plaintext N c = (if b then N / 2 else 0) →
      EncryptsBit N c b ((if b then 1 else 0) / (2 * N)) ∧
        phaseError N c b = (if b then 1 else 0) / (2 * N) ∧
        ((if b then 1 else 0) / (2 * N) : ℝ) ≤ 1 / (2 * Nstar t)) ∧
    (∀ (c : ZMod (N ^ 2)) (b : Bool) (E : ℝ), EncryptsBit N c b E → E < 1 / 4 →
      decodedBit N c = b)

end LevelledHE.Statements

end
