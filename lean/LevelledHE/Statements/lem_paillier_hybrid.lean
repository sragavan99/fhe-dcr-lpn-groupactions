module

public import LevelledHE.Defs.Hybrids
public import LevelledHE.Defs.Params
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic

/-!
# `lem:paillier-hybrid`

`lem:paillier-hybrid`, paper-v2 p1_security.tex at f8b6d4a6. The lemma uses
`dcrModulusLaw t`, with `t = (params α θ δ' λ).t` depending only on `θ`.
The bound `2 ^ (-dcrExponent εD t)` is the advantage bound of `asm:dcr`.

Under L1, the simulator and adversary are strict polynomial-time machines
with polynomially bounded advice. The simulator takes the binary modulus
and returns one word encoding `(aux, μ)` from a single run. Natural
representatives for `μ` are reduced modulo `N` by `encrypt`. For each of the
two view laws, the simulator and the fresh uniform unit are sampled
independently given `N`. The two marginal laws give the two acceptance
probabilities.

The paper defines the experiment for `t ≥ 3`. Lean uses the total
`dcrModulusLaw`; `eventually_three_le_t` in `Sanity/Hybrids.lean` places
all sufficiently large `λ` in the paper's domain, since `θ εD > 1` and
`εD > 0` give `θ > 0`. The threshold may depend on the simulator and
adversary. The simulator's advice can carry the hybrid position used in
the proof of `thm:levelled-secure`.
-/

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Cslib.Probability LevelledHE Turing.MultiTapeTM

/-- `lem:paillier-hybrid`, paper-v2 p1_security.tex at f8b6d4a6.
Assume `asm:dcr` with exponent `ε_D`, and let `θ ε_D > 1`. For each `λ` at which the parameter
`t` of `def:params` is at least `3`, let `N = p q`
with `p, q` as in `asm:dcr` for this `t`, and let `𝖲𝗂𝗆_λ` be a circuit with random coins, of size
polynomial in `λ`, that on input `N` outputs a pair `(𝖺𝗎𝗑, μ)` with `μ ∈ ℤ_N`. Let `ρ` and `υ` be
uniform in `ℤ_{N²}^*` given `N`, and independent of each other and of the coins of `𝖲𝗂𝗆_λ` given `N`;
let `Enc_N(μ) = [(1+N)^μ ρ^N]_{N²}` be the encryption of `μ` with the fresh randomness `ρ`. Then for
every family of circuits `𝒜_λ` of size polynomial in `λ` and all sufficiently large `λ`,
`|Pr[𝒜_λ(N, 𝖺𝗎𝗑, Enc_N(μ)) = 1] - Pr[𝒜_λ(N, 𝖺𝗎𝗑, υ) = 1]| ≤ 2^{-(2t-2)^{ε_D}}`. -/
def lem_paillier_hybrid : Prop :=
  ∀ (εD : ℝ) (α θ δ' : ℚ), 0 < εD → DCRAssumption εD → 1 < (θ : ℝ) * εD →
  ∀ Sim : (ℕ × List Bool) × List Bool → ProbComp (List Bool × ℕ),
    IsPPTOn encAdvisedInput (encProd encBits encNat) Sim →
  ∀ simAdvice : ℕ → List Bool, PolynomiallyBounded (fun lam => (simAdvice lam).length) →
  ∀ A : (ℕ × List Bool) × List Bool → ProbComp Bool, IsPPTOn encAdvisedInput encBool A →
  ∀ advice : ℕ → List Bool, PolynomiallyBounded (fun lam => (advice lam).length) →
  ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
    (Game.advantage
        (distinguishingGame
          (paillierRealWord (params α θ δ' lam).t
            fun N => ProbComp.eval (Sim ((lam, simAdvice lam), encNat N)))
          fun x => A ((lam, advice lam), x))
        (distinguishingGame
          (paillierRandomWord (params α θ δ' lam).t
            fun N => ProbComp.eval (Sim ((lam, simAdvice lam), encNat N)))
          fun x => A ((lam, advice lam), x)) : ℝ) ≤
      (2 : ℝ) ^ (-dcrExponent εD (params α θ δ' lam).t)

end LevelledHE.Statements

end
