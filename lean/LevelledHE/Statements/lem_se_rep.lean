module

public import LevelledHE.Defs.SE.Transition

@[expose] public section

namespace LevelledHE.Statements

open scoped BigOperators

/-- `lem:se-rep`, short-exponent write-up s6_read.tex at a7d4e8d8.
The least representative offsets exist also for zero or nonunit components. The selected
product includes the constant factor, obeys the size and CRT-prime bounds, and for a valid
pair at its true point reduces modulo `N²` to `1 + N[Qμ]_N`. -/
def lem_se_rep : Prop :=
  ∀ lam : ℕ, SE.SetupTests lam →
    let π := (SE.params lam).toTransitionParams
    ∀ N : ℕ, SE.IsKeyModulus π N → ∀ c : SE.Pair, SE.PairInRange N c →
    let b := SE.readBase π N c
    let R (j : Fin (π.ell + 1)) := LevelledHE.representative π.P N (b j)
    -- (a)
    (∀ j,
      let search := LevelledHE.representativeSearch π.P N (b j)
      let offset := LevelledHE.representativeOffset π.P N (b j)
      search.1 = some offset ∧ offset ≤ π.K ∧ search.2 ≤ π.K * (π.K + 1) ∧
        (∀ P ∈ π.P, ¬ P ∣ R j) ∧
        (∀ h < offset, ∃ P ∈ π.P, P ∣ b j + h * N ^ 2)) ∧
    -- (b)
    (∀ j, 1 ≤ R j ∧ R j < (π.K + 1) * N ^ 2 ∧
      (R j : ZMod (N ^ 2)) = (b j : ZMod (N ^ 2))) ∧
    -- (c)
    (∀ z : SE.Var π → Bool,
      let X := SE.representativeProduct π N c z
      let size := SE.TransitionParams.crtProductBound π.ell π.t π.Kstar
      0 < X ∧ X < size ∧ size < π.Q ∧
      (X : ZMod (N ^ 2)) =
        (b 0 : ZMod (N ^ 2)) * (∏ i : SE.Var π, if z i then (b i.succ : ZMod (N ^ 2)) else 1) ∧
      (∀ P ∈ π.P, ¬ P ∣ X)) ∧
    -- (d)
    (∀ (x μ : ℕ), x < 2 ^ π.ell → SE.IsPairPlaintext N x c μ →
      (SE.representativeProduct π N c (SE.truePoint x) : ZMod (N ^ 2)) =
        SE.pairCore N x c ^ π.Q ∧
      SE.pairCore N x c ^ π.Q =
        1 + (N : ZMod (N ^ 2)) * ((π.Q * μ % N : ℕ) : ZMod (N ^ 2)))

end LevelledHE.Statements

end
