module

public import LevelledHE.Defs.Gates

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE

/-- `lem:one-slot` (paper-v2 p1_gates.tex at f8b6d4a6).
Fix a transition key from `N` to `N'` (admissible parameters) and a slot with output `c'`.
Write `J = |𝓘|` for the dictionary cardinality and `N_* = 2^{2t-2}`.
(a) For every choice of coins (and operands that are units, as slots take), `c'` is a unit of
`ℤ_{N'²}^*` and its plaintext `μ'` satisfies `‖μ'/N' - Ψ(𝐳(𝐟))‖_{ℝ/ℤ} ≤ J/(2N_*)`.
(b) If the operands encrypt bits `b₁` (and `b₂`) with phase error at most `E ≤ 1/8` and every lifted
read of the slot satisfies its interval event, then the output of a NAND slot encrypts
`NAND(b₁, b₂)` with phase error at most `4(K+4)(E + K/N_*²) + 2(E + K/N_*²)² + J/(2N_*)`, and the
output of an identity slot encrypts `b₁` with phase error at most `E + K/N_*² + J/(2N_*)`.
(c) The output of a constant slot for `b` has plaintext `⌊N'/2⌋ b`, so `lem:paillier`(e) gives
phase error at most `1/(2N_*)`. -/
def lem_one_slot : Prop :=
  ∀ π : TransitionParams, π.Admissible → ∀ key : TransitionKey π, key.Valid →
    let N := key.pub.N
    let N' := key.pub.N'
    let J : ℝ := numMonomials π
    let Ns : ℝ := Nstar π.t
    let K : ℝ := π.K
    -- (a)
    (∀ (gate : SlotGate) (coins : SlotCoins π), gate.OperandsUnits N →
      IsUnit ((slotOutput key.pub gate coins : ℕ) : ZMod (N' ^ 2)) ∧
      distToInt ((plaintext N' (slotOutput key.pub gate coins) : ℝ) / N' -
          (slotPsi key.pub coins gate (truePoint key.mask) : ℝ)) ≤ J / (2 * Ns)) ∧
    -- (b)
    (∀ (c₁ c₂ : ℕ) (b₁ b₂ : Bool) (E : ℝ) (coins : SlotCoins π), E ≤ 1 / 8 →
      EncryptsBit N c₁ b₁ E → EncryptsBit N c₂ b₂ E →
      SlotReadsInInterval key coins (.nand c₁ c₂) →
      EncryptsBit N' (slotOutput key.pub (.nand c₁ c₂) coins) (!(b₁ && b₂))
        (4 * (K + 4) * (E + K / Ns ^ 2) + 2 * (E + K / Ns ^ 2) ^ 2 + J / (2 * Ns))) ∧
    (∀ (c : ℕ) (b : Bool) (E : ℝ) (coins : SlotCoins π), E ≤ 1 / 8 → EncryptsBit N c b E →
      SlotReadsInInterval key coins (.id c) →
      EncryptsBit N' (slotOutput key.pub (.id c) coins) b (E + K / Ns ^ 2 + J / (2 * Ns))) ∧
    -- (c)
    (∀ (b : Bool) (coins : SlotCoins π),
      plaintext N' (slotOutput key.pub (.const b) coins) = (if b then N' / 2 else 0) ∧
      EncryptsBit N' (slotOutput key.pub (.const b) coins) b (1 / (2 * Ns)))

end LevelledHE.Statements

end
