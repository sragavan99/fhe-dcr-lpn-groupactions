module

public import LevelledHE.Defs.Transition
public import Mathlib.Algebra.MvPolynomial.Variables

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE MvPolynomial
open scoped Matrix

/-- `lem:residue-poly` (paper-v2 p1_read.tex at f8b6d4a6).
Fix a transition key (admissible parameters), `r ∈ ℛ`, `𝛚 ∈ 𝔽_r^{4t}` and
`s ∈ {0, …, r-1}`, and let `Y` be the lifted read of `𝛚` at `r`.
(a) Every `κ̃_{j,a}` lies in `{κ_{j,a} - r, κ_{j,a}}`, is congruent to `κ_{j,a}` modulo `r`, and has
mean `0` (over its uniform coin in `{0, …, r-1}`); for every choice of the coins,
`Y(𝐳(𝐟)) ≡ 𝛚^⊤𝐱 (mod r)`, with `𝐱` the bits of `D^{(Q)}_N`.
(b) For every choice of the coins, the multilinear polynomial `β_{r,s}(Y)` has integer
coefficients, uses only variables of field `r`, and has degree at most `2W_r`. At every
`𝐳 ∈ {0,1}^V` with `|Y(𝐳)| ≤ W_r` its value is `[Y(𝐳) ≡ s (mod r)]`.
(c) On the interval event, the value of `β_{r,s}(Y)` at the true point is `[𝛚^⊤𝐱 ≡ s (mod r)]`.
(Integer coefficients hold by the type `MvPolynomial (Var π) ℤ`; multilinearity holds by
construction, `residuePoly` being a `multilinearOf`, a combination of square-free monomials, and
not by the type, which also allows `X_v^2`.) -/
def lem_residue_poly : Prop :=
  ∀ π : TransitionParams, π.Admissible → ∀ key : TransitionKey π, key.Valid →
  ∀ r ∈ π.R, ∀ (ω : Fin (4 * π.t) → ZMod r) (s : ℕ), s < r →
    let x : Fin (4 * π.t) → ZMod r := fun i => if exponentBits π key.pub.N i then 1 else 0
    -- (a)
    (∀ (v : Var π) (h : v.r = r) (u : ℕ), u < r →
      let κ := kappa key.pub r ω v h
      (liftCoeff r κ u = (κ : ℤ) - r ∨ liftCoeff r κ u = κ) ∧
        liftCoeff r κ u ≡ κ [ZMOD (r : ℤ)]) ∧
    (∀ (v : Var π) (h : v.r = r),
      ∑ u ∈ Finset.range r, liftCoeff r (kappa key.pub r ω v h) u = 0) ∧
    (∀ u : ReadCoins π r,
      boolEval (truePoint key.mask) (liftedRead key.pub r ω u) ≡ ((ω ⬝ᵥ x).val : ℤ)
        [ZMOD (r : ℤ)]) ∧
    -- (b)
    (∀ u : ReadCoins π r,
      ((residuePoly π r s (liftedRead key.pub r ω u)).totalDegree ≤ 2 * π.W r ∧
        ∀ v ∈ (residuePoly π r s (liftedRead key.pub r ω u)).vars, v.r = r) ∧
      ∀ z : Var π → Bool, |boolEval z (liftedRead key.pub r ω u)| ≤ (π.W r : ℤ) →
        boolEval z (residuePoly π r s (liftedRead key.pub r ω u)) =
          if boolEval z (liftedRead key.pub r ω u) ≡ (s : ℤ) [ZMOD (r : ℤ)] then 1 else 0) ∧
    -- (c)
    (∀ u : ReadCoins π r, IntervalEvent key r (liftedRead key.pub r ω u) →
      boolEval (truePoint key.mask) (residuePoly π r s (liftedRead key.pub r ω u)) =
        if ω ⬝ᵥ x = (s : ZMod r) then 1 else 0)

end LevelledHE.Statements

end
