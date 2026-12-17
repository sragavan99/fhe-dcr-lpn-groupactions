module

public import LevelledHE.Defs.SE.Pairs
public import LevelledHE.Defs.SE.Params

@[expose] public section

namespace LevelledHE.Statements

open scoped BigOperators

/-- `lem:se-pair`, short-exponent write-up s5_pairs.tex at a7d4e8d8.
For each key modulus, the message base has order `N`, validity determines the plaintext,
encryption is valid, and products and signed powers add and scale plaintexts. The middle
interval decides the bit of a valid pair, including the exact phase of the half turn. -/
def lem_se_pair : Prop :=
  ∀ (π : SE.TransitionParams) (N x : ℕ), SE.IsKeyModulus π N →
    -- (a)
    ((∀ μ : ℤ,
      SE.residuePow N (1 + N) μ =
        1 + (N : ZMod (N ^ 2)) * (LevelledHE.res μ N : ZMod (N ^ 2))) ∧
      IsUnit (1 + (N : ZMod (N ^ 2))) ∧ orderOf (1 + (N : ZMod (N ^ 2))) = N) ∧
    -- (b)
    (∀ (c : SE.Pair) (μ μ' : ℕ), SE.IsPairPlaintext N x c μ →
      SE.IsPairPlaintext N x c μ' → μ = μ') ∧
    -- (c)
    (∀ (g : ℕ), IsUnit (g : ZMod (N ^ 2)) → ∀ (μ : ℤ) (ρ : ℕ),
      let h := ((g : ZMod (N ^ 2)) ^ x).val
      SE.IsPairPlaintext N x (SE.encryptPair N g h μ ρ) (LevelledHE.res μ N)) ∧
    -- (d)
    (∀ (c c' : SE.Pair) (μ μ' : ℕ), SE.IsPairPlaintext N x c μ →
      SE.IsPairPlaintext N x c' μ' →
      SE.IsPairPlaintext N x (SE.pairMul N c c') ((μ + μ') % N)) ∧
    (∀ (c : SE.Pair) (μ : ℕ), SE.IsPairPlaintext N x c μ → ∀ e : ℤ,
      let m := LevelledHE.res (e * μ) N
      SE.IsPairPlaintext N x (SE.pairPow N c e) m ∧
      SE.IsPairPlaintext N x (SE.pairPow N c (LevelledHE.res e N)) m) ∧
    -- (e)
    (∀ (c : SE.Pair) (b : Bool), SE.IsPairPlaintext N x c (N / 2 * b.toNat) →
      let e : ℝ := (b.toNat : ℝ) / (2 * N)
      SE.EncryptsBit N x c b e ∧ SE.phaseError N x c b = e ∧ e ≤ 1 / (2 * (Nstar π.t : ℝ))) ∧
    (∀ (c : SE.Pair) (b : Bool) (E : ℝ), SE.EncryptsBit N x c b E → E < 1 / 4 →
      SE.decodedBit N x c = b) ∧
    (∀ (c : SE.Pair) (μ : ℕ), SE.IsPairPlaintext N x c μ →
      SE.bitX N x c = SE.decodedBit N x c ∧ SE.decodedBit N x c = LevelledHE.decodeBit N μ)

end LevelledHE.Statements

end
