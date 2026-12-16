module

public import LevelledHE.Defs.Transition

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE

/-- `lem:rep` (paper-v2 p1_setup.tex at f8b6d4a6).
For `4t` unit residues `cᵢ` in `[1,N²)`, search offsets `0, …, K` for the least `hᵢ` such that
no CRT prime divides `bᵢ = cᵢ + hᵢ N²`. (a) Each offset exists and the search uses at most
`K(K+1)` divisibility tests. (b) Each `bᵢ` lies in `[1,(K+1)N²)` and is congruent to `cᵢ` modulo
`N²`. (c) Any bit-selected product `X` of representatives lies in `(0,Q)`, agrees with the
product of the original residues modulo `N²`, and is divisible by none of the CRT primes. -/
def lem_rep : Prop :=
  ∀ π : TransitionParams, π.Admissible → ∀ N : ℕ, IsModulus π.t N →
  ∀ c : Fin (4 * π.t) → ℕ, (∀ i, 0 < c i ∧ c i < N ^ 2 ∧ IsUnit (c i : ZMod (N ^ 2))) →
    -- (a)
    (∀ i,
      let search := representativeSearch π.P N (c i)
      let h := representativeOffset π.P N (c i)
      search.1 = some h ∧ h ≤ π.K ∧ search.2 ≤ π.K * (π.K + 1) ∧
        (∀ P ∈ π.P, ¬ P ∣ representative π.P N (c i)) ∧
        (∀ h' < h, ∃ P ∈ π.P, P ∣ c i + h' * N ^ 2)) ∧
    -- (b)
    (∀ i,
      let b := representative π.P N (c i)
      1 ≤ b ∧ b < (π.K + 1) * N ^ 2 ∧ (b : ZMod (N ^ 2)) = (c i : ZMod (N ^ 2))) ∧
    -- (c)
    ∀ x : Fin (4 * π.t) → Bool,
      let X := representativeProduct π N c x
      0 < X ∧ X < π.Q ∧
        (X : ZMod (N ^ 2)) = (∏ i, if x i then (c i : ZMod (N ^ 2)) else 1) ∧
        (∀ P ∈ π.P, ¬ P ∣ X)

end LevelledHE.Statements

end
