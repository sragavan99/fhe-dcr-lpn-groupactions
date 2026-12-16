module

public import LevelledHE.Defs.Transition

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE

/-- `lem:checksum` (paper-v2 p1_setup.tex at f8b6d4a6).
For each `P ∈ 𝒫` let `S_P` be the checksum of the selected representatives `b_i` of the
squarings of a unit `c` under `N`. Then `S_P ∈ [0,T]`, `g_P^{S_P} ≡ X (mod P)`, and
`tab_P(S_P) = [[X (Q/P)^{-1}]_P · P^{-1}]_{N²}`, where `X = ∏_{i<4t} b_i^{x_i}`. -/
def lem_checksum : Prop :=
  ∀ π : TransitionParams, π.Admissible → ∀ N : ℕ, IsModulus π.t N →
  ∀ c : ZMod (N ^ 2), IsUnit c → ∀ P ∈ π.P, ∀ x : Fin (4 * π.t) → Bool,
    let X := representativeProduct π N (fun i => squarings N c i) x
    let S := checksum π N c P x
    S ≤ π.T ∧
    (leastGenerator P : ZMod P) ^ S = (X : ZMod P) ∧
    tab π N P S =
      ((((X : ZMod P) * ((π.Q / P : ℕ) : ZMod P)⁻¹).val : ZMod (N ^ 2)) *
        ((P : ZMod (N ^ 2))⁻¹)).val

end LevelledHE.Statements

end
