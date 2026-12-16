module

public import LevelledHE.Defs.G.Predicate

@[expose] public section

namespace LevelledHE.Statements

open G

/-- `lem:g-predicate`, paper-v3 g_read.tex at 42f397fa. For a residue predicate with map
`𝗊`, the product uses `Amp_κ(𝒵)` with the Fermat lift `𝒵`. It has the stated degree,
coefficient denominators and circular error. -/
def lem_g_predicate : Prop :=
  ∀ (b degree count kappa : ℕ) (predicate : ResiduePredicate b)
    (input : MultilinearPolynomial ℚ),
    predicate.prime.Prime → 1 ≤ kappa → input.Bounded b degree → input.size ≤ count →
    let output := multiplyPredicate predicate kappa input
    output.Bounded b (degree + (2 * kappa - 1) * (predicate.prime - 1)) ∧
    (∀ mask : ℕ, (output.getD mask 0).den ∣ predicate.prime ^ kappa) ∧
    ∀ actor : ℕ, actor < 2 ^ b →
      distToInt ((output.eval actor : ℝ) -
        (P2.bitNat (predicate.eval actor) : ℝ) * (input.eval actor : ℝ)) ≤
          (count : ℝ) / (2 * (predicate.prime : ℝ) ^ kappa)

end LevelledHE.Statements
