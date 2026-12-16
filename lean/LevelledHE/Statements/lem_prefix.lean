module

public import LevelledHE.Defs.Amplifier
public import LevelledHE.Defs.Params
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic

/-!
# `lem:prefix`

`lem:prefix`, paper-v2 app_amplification.tex at f8b6d4a6. The parameters
are those of `def:params` at a template. Choose `r_λ ∈ ℛ` wherever
`SetupTests` passes and use `d = 4n+1`, `d₀ = 2n+1`, and `τ = τ_r`.

Under L1, `NonuniformlyIndistinguishable` quantifies over strict
polynomial-time machines with polynomially bounded advice. Their
advantage between the encoded laws of `(B, B f)` and `(B, u)` is their
gap in the prefix experiment. The two laws coincide wherever a test
fails, so the gap there is zero.

The family instance `[∀ λ, NeZero (r λ)]` makes the fields finite.
At passing setups this follows from `r λ ∈ ℛ`. At failed setups any
nonzero modulus can be used for the shared law.
-/

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Cslib.Probability LevelledHE

open Classical in
/-- `lem:prefix`, paper-v2 app_amplification.tex at f8b6d4a6.
Let `(α, θ, δ')` be a template for `(ε_D, δ, ε_L)`, and assume `asm:lpn` with time exponent `ε_L`
and noise exponent `δ`. For each `λ` at which the setup tests pass, let `r_λ ∈ ℛ`,
with the parameters `n = n_{r_λ}`, `d = d_{r_λ}`, `d₀ = 2n+1` and `τ = τ_{r_λ}`, and let `𝒜_λ` be a
circuit with random coins, of size polynomial in `λ`, that maps `𝔽_{r_λ}^{d₀×d} × 𝔽_{r_λ}^{d₀}` to
`{0,1}`. Let the gap of `𝒜_λ` in the prefix experiment,
`|Pr[𝒜_λ(B, B f) = 1] - Pr[𝒜_λ(B, u) = 1]|`, be defined as `0` at every `λ` at which a setup test
fails. Then the gap is negligible in `λ`.

As stated: for every function `λ ↦ r_λ` with `r_λ ∈ ℛ` wherever the setup tests pass, the encoded
law of `(B, B f)` where the tests pass and of `(B, u)` where one fails, and the encoded law of
`(B, u)` (`B` uniform in `𝔽_r^{d₀×d}`, `f ∼ 𝒟_τ^d`, `u` uniform in `𝔽_r^{d₀}`), are nonuniformly
indistinguishable: every strict-PPT test with polynomially bounded advice has negligible
advantage, which is its gap where the tests pass and `0` elsewhere. -/
def lem_prefix : Prop :=
  ∀ (εD δ εL : ℝ) (α θ δ' : ℚ), IsTemplate εD δ εL α θ δ' → LPNAssumption εL δ →
  ∀ (r : ℕ → ℕ) [∀ lam, NeZero (r lam)],
    (∀ lam, SetupTests α θ δ' lam → r lam ∈ (params α θ δ' lam).Rlist) →
    NonuniformlyIndistinguishable
      (fun lam => if SetupTests α θ δ' lam then
          prefixRealWord (r lam) ((params α θ δ' lam).n (r lam)) ((params α θ δ' lam).tau (r lam))
        else prefixRandomWord (r lam) ((params α θ δ' lam).n (r lam)))
      (fun lam => prefixRandomWord (r lam) ((params α θ δ' lam).n (r lam)))

end LevelledHE.Statements

end
