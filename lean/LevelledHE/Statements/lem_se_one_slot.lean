module

public import LevelledHE.Defs.SE.Gates

@[expose] public section

namespace LevelledHE.Statements

/-- `lem:se-one-slot`, short-exponent write-up s7_gates.tex at a7d4e8d8.
For every valid transition table, the slot output is valid under the target exponent and its
phase rounds `Ψ` to within `J/(2N_*)`. Part (a) permits every operand pair and uses the
operands only through their residues modulo `N²`. Good reads propagate the input errors through
NAND and identity with the stated bounds. A constant slot has plaintext `⌊N/2⌋b`. -/
def lem_se_one_slot : Prop :=
  ∀ lam : ℕ, SE.SetupTests lam →
    let π := (SE.params lam).toTransitionParams
    ∀ key : SE.TransitionKey π, key.Valid →
      let N := key.pub.N
      let J : ℝ := SE.numMonomials π
      let Ns : ℝ := LevelledHE.Nstar π.t
      let K : ℝ := π.K
      (∀ (gate : SE.SlotGate) (coins : SE.SlotCoins π),
        let out := SE.slotOutput key.pub gate coins
        ∃ μ : ℕ, SE.IsPairPlaintext N key.dst out μ ∧
          LevelledHE.distToInt ((μ : ℝ) / N -
            (SE.slotPsi key.pub coins gate (SE.truePoint key.src) : ℝ)) ≤ J / (2 * Ns)) ∧
      (∀ (c₁ c₂ : SE.Pair) (b₁ b₂ : Bool) (E : ℝ) (coins : SE.SlotCoins π),
        E ≤ 1 / 8 → SE.EncryptsBit N key.src c₁ b₁ E → SE.EncryptsBit N key.src c₂ b₂ E →
        SE.SlotReadsInInterval key coins (.nand c₁ c₂) →
        let E' := E + K / Ns ^ 2
        SE.EncryptsBit N key.dst (SE.slotOutput key.pub (.nand c₁ c₂) coins) (!(b₁ && b₂))
          (4 * (K + 4) * E' + 2 * E' ^ 2 + J / (2 * Ns))) ∧
      (∀ (c : SE.Pair) (b : Bool) (E : ℝ) (coins : SE.SlotCoins π),
        E ≤ 1 / 8 → SE.EncryptsBit N key.src c b E → SE.SlotReadsInInterval key coins (.id c) →
        SE.EncryptsBit N key.dst (SE.slotOutput key.pub (.id c) coins) b (E + K / Ns ^ 2 + J / (2 * Ns))) ∧
      (∀ (b : Bool) (coins : SE.SlotCoins π),
        let out := SE.slotOutput key.pub (.const b) coins
        SE.IsPairPlaintext N key.dst out ((N / 2) * b.toNat) ∧
          SE.EncryptsBit N key.dst out b (1 / (2 * Ns)))

end LevelledHE.Statements

end
