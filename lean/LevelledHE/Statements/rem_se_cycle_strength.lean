module

public import LevelledHE.Defs.SE.Cycle

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Filter

/-- `rem:se-cycle-strength`, short-exponent write-up s11_closed.tex at a7d4e8d8.
The table-free comparison concerns size in `λ`, translated to `2^O(ell^(2/3))`.
Every marked exponent above `2/3` eventually covers the table-free scale. The full table
contains encryptions of every key monomial up to degree `d`, providing the stated form of
key-dependent-message security. Keeping degree-one rows gives the weak circular game.
The recorded observations about known attacks are context. -/
def rem_se_cycle_strength : Prop :=
  (∀ lam, let p := SE.params lam; (p.v : ℝ) ≤ (p.ell : ℝ) ^ ((2 : ℝ) / 3)) ∧
  (∀ size : ℕ → ℕ, PolynomiallyBounded size →
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ lam : ℕ in atTop,
      let p := SE.params lam
      (size lam : ℝ) ≤ (2 : ℝ) ^ (c * (p.v : ℝ)) ∧
        (2 : ℝ) ^ (c * (p.v : ℝ)) ≤ (2 : ℝ) ^ (c * (p.ell : ℝ) ^ ((2 : ℝ) / 3))) ∧
  (∀ ε : ℝ, (2 : ℝ) / 3 < ε → ε < 1 →
    (∀ c : ℝ, 0 ≤ c → ∀ᶠ lam : ℕ in atTop,
      let p := SE.params lam
      (2 : ℝ) ^ (c * (p.ell : ℝ) ^ ((2 : ℝ) / 3)) ≤ (2 : ℝ) ^ SE.seddhExponent ε p.ell) ∧
    Negligible (fun lam => Real.toNNReal ((2 : ℝ) ^ (-SE.seddhExponent ε (SE.params lam).ell)))) ∧
  (∀ P : SE.PrimeSampler, ∀ ε : ℝ, (2 : ℝ) / 3 < ε → ε < 1 →
    SE.SEDDHAssumption P SE.seT ε →
      NonuniformlyIndistinguishable (fun lam => SE.tableFreeDDHGame P lam false)
        (fun lam => SE.tableFreeDDHGame P lam true)) ∧
  (∀ P : SE.PrimeSampler, SE.KeyCycleAssumption P →
    let degreeOne := fun (lam : ℕ) (z : Bool) =>
      SE.keyCycleGameWith P lam { (SE.params lam).toTransitionParams with d := 1 }
        (SE.keyCycleChallenge z)
    SE.KeyCycleCpaSecurity P ∧
    NonuniformlyIndistinguishable (fun lam => degreeOne lam false) (fun lam => degreeOne lam true))

end LevelledHE.Statements

end
