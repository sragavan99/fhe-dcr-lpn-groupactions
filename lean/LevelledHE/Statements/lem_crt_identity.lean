module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace LevelledHE.Statements

/-- `lem:crt-identity` (paper-v2 p1_setup.tex at f8b6d4a6).
Let `𝒫` be a nonempty set of `K` distinct primes with product `Q`, and `X` an integer with
`0 ≤ X < Q`. Then `Σ_{P∈𝒫} (Q/P) [X (Q/P)^{-1}]_P = X + kQ` for an integer `k` with `0 ≤ k < K`,
where `(Q/P)^{-1}` is an inverse modulo `P`. `lem:bounded-lift` obtains nonemptiness from
`TransitionParams.Admissible`. -/
def lem_crt_identity : Prop :=
  ∀ S : Finset ℕ, S.Nonempty → (∀ P ∈ S, P.Prime) → ∀ X : ℤ, 0 ≤ X → X < ∏ P ∈ S, (P : ℤ) →
    ∃ k : ℤ, 0 ≤ k ∧ k < S.card ∧
      ∑ P ∈ S, (((∏ P' ∈ S, P') / P : ℕ) : ℤ) *
          (((X : ZMod P) * (((∏ P' ∈ S, P') / P : ℕ) : ZMod P)⁻¹).val : ℤ) =
        X + k * ∏ P ∈ S, (P : ℤ)

end LevelledHE.Statements

end
