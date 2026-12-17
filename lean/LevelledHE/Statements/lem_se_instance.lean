module

public import LevelledHE.Defs.SE.Assumptions
public import LevelledHE.Defs.SE.Params

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.SE

/-- `lem:se-instance`, short-exponent write-up s2_assumption.tex at a7d4e8d8.
The construction's exponent and modulus lengths instantiate the assumption at `v ≥ 2`,
and the real hardness scale and the assumption cutoff transfer to `v`. -/
def lem_se_instance : Prop :=
  ∀ v : ℕ, 2 ≤ v →
    let p := paramsAtV v
    let ell := p.ell
    v ^ 3 ≤ ell ^ 2 ∧ ell ^ 2 < (v + 1) ^ 3 ∧
    Nat.nthRoot 3 (ell ^ 2) = v ∧ seT ell = p.t ∧ p.t = v ^ 4 ∧
    (∀ ε : ℝ, 0 < ε → (v : ℝ) ^ (3 * ε / 2) ≤ seddhExponent ε ell) ∧
    (∀ ell₀ : ℕ, ⌈(ell₀ : ℝ) ^ ((2 : ℝ) / 3)⌉₊ ≤ v → ell₀ ≤ ell)

end LevelledHE.Statements

end
