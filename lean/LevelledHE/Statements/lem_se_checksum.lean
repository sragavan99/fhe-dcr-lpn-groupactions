module

public import LevelledHE.Defs.SE.Transition

@[expose] public section

namespace LevelledHE.Statements

open scoped BigOperators

/-- `lem:se-checksum`, short-exponent write-up s6_read.tex at a7d4e8d8.
The affine checksum is in range, exponentiates to the selected product modulo `P`,
and selects its CRT table entry. -/
def lem_se_checksum : Prop :=
  ∀ lam : ℕ, SE.SetupTests lam →
    let π := (SE.params lam).toTransitionParams
    ∀ N : ℕ, SE.IsKeyModulus π N → ∀ c : SE.Pair, SE.PairInRange N c →
    ∀ P ∈ π.P, ∀ z : SE.Var π → Bool,
      let X := SE.representativeProduct π N c z
      let S := SE.checksum π N c P z
      S ≤ (π.ell + 1) * (P - 2) ∧ (π.ell + 1) * (P - 2) ≤ π.T ∧
      (LevelledHE.leastGenerator P : ZMod P) ^ S = (X : ZMod P) ∧
      SE.tab π N P S =
        ((((X : ZMod P) * ((π.Q / P : ℕ) : ZMod P)⁻¹).val : ZMod (N ^ 2)) *
          ((P : ZMod (N ^ 2))⁻¹)).val

end LevelledHE.Statements

end
