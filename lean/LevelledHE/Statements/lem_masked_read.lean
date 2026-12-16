module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace LevelledHE.Statements

open scoped Matrix

/-- `lem:masked-read` (paper-v2 p1_read.tex at f8b6d4a6).
For every prime `r`, every matrix `𝐀_r ∈ 𝔽_r^{4t×d}`, all vectors `𝐟_r ∈ 𝔽_r^d` and
`𝐱 ∈ 𝔽_r^{4t}` with `𝐲_r = 𝐀_r 𝐟_r + 𝐱`, and every `𝛚 ∈ 𝔽_r^{4t}`,
`𝛚^⊤𝐱 = 𝛚^⊤𝐲_r - (𝐀_r^⊤𝛚)^⊤𝐟_r` in `𝔽_r`, and, with
`κ_{j,a} = [-a (𝐀_r^⊤𝛚)_j]_r`, `𝛚^⊤𝐱 ≡ [𝛚^⊤𝐲_r]_r + Σ_j Σ_{a≠0} κ_{j,a} z_{r,j,a}(𝐟) (mod r)`,
where `z_{r,j,a}(𝐟) = [f_{r,j} = a]` and `a` ranges over `1, …, r-1`. -/
def lem_masked_read : Prop :=
  ∀ (r t d : ℕ), r.Prime → ∀ (A : Matrix (Fin (4 * t)) (Fin d) (ZMod r)) (f : Fin d → ZMod r)
    (x y ω : Fin (4 * t) → ZMod r), y = A *ᵥ f + x →
    ω ⬝ᵥ x = ω ⬝ᵥ y - (Aᵀ *ᵥ ω) ⬝ᵥ f ∧
    ((ω ⬝ᵥ x).val : ℤ) ≡ ((ω ⬝ᵥ y).val : ℤ) +
        ∑ j : Fin d, ∑ a ∈ Finset.Ioo 0 r,
          ((-(a : ZMod r) * (Aᵀ *ᵥ ω) j).val : ℤ) * (if f j = (a : ZMod r) then 1 else 0)
      [ZMOD (r : ℤ)]

end LevelledHE.Statements

end
