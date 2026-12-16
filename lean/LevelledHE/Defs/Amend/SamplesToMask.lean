module

public import LevelledHE.Defs.Amplifier

/-! Exact syndrome sampling for `lem:samples-to-mask`. -/

@[expose] public section

namespace LevelledHE

open Cslib.Probability
open scoped Matrix

/-- The map `Syn` from paper-v2 p1_security.tex at f625dadd.
Draw independent top-up noise and a uniform ordered left-kernel basis, then keep the first
`k` rows of the basis and of its product with the noisy sample vector. The rank test
depends only on the input matrix and returns `none` on a rank-deficient input. -/
noncomputable def samplesToMask (r n k : ℕ) [Fact r.Prime] (rows_le : k ≤ 3 * n + 1)
    (tauEta tau : ℝ)
    (A : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)) (o : Fin (4 * n + 1) → ZMod r) :
    PMF (Option (Matrix (Fin k) (Fin (4 * n + 1)) (ZMod r) × (Fin k → ZMod r))) :=
  if A.rank < n then PMF.pure none
  else (replacementNoiseVec r (topUpRate tauEta tau) (4 * n + 1)).bind fun extra =>
    (leftKernelBasisLaw r (3 * n + 1) A).map fun G =>
      some (G.submatrix (Fin.castLE rows_le) id, (G *ᵥ (o + extra)) ∘ Fin.castLE rows_le)

end LevelledHE

end
