module

public import LevelledHE.Defs.SE.Transition

@[expose] public section

namespace LevelledHE.Statements

open scoped BigOperators

/-- `lem:se-derived-bits`, short-exponent write-up s5_pairs.tex at a7d4e8d8.
Raising a singleton table entry to `⌊N/2⌋` deterministically encrypts the corresponding
source bit under the target exponent with error at most `1/(2N_*)`. -/
def lem_se_derived_bits : Prop :=
  ∀ lam : ℕ, SE.SetupTests lam →
    let π := (SE.params lam).toTransitionParams
    ∀ key : SE.TransitionKey π, key.Valid → ∀ i : SE.Var π,
      let N := key.pub.N
      let b := SE.truePoint key.src i
      let c := SE.derivedBit key.pub i
      SE.IsPairPlaintext N key.dst c (N / 2 * b.toNat) ∧
        SE.EncryptsBit N key.dst c b (1 / (2 * (Nstar π.t : ℝ)))

end LevelledHE.Statements

end
