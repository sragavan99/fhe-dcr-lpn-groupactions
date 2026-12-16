module

public import LevelledHE.Defs.Hybrids
public import LevelledHE.Defs.Params
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Languages.Probabilistic.Notation
public import Cslib.Crypto.Negligible
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `lem:mask-hybrid`

`lem:mask-hybrid`, paper-v2 p1_security.tex at f8b6d4a6, with its proof under
`asm:lpn` in app_amplification.tex. The reduction applies `lem:prefix` to the
unclipped experiment and adds the weight-cap error. `lem:chernoff` bounds this
error using the mean `d * tauBar r τ`, equal to `(1 - 1/r) * d * τ`.
-/

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Cslib.Probability LevelledHE Turing.MultiTapeTM

open Classical in
/-- `lem:mask-hybrid`, paper-v2 p1_security.tex at f8b6d4a6. Fix a template
and assume `asm:lpn`. For each `λ` where the setup tests pass choose `r = r_λ ∈ ℛ`. The real
view consists of `(aux, A_r, A_r f_r + x)`, where the simulator produces `(aux, x)`, `A_r` is
uniform in `𝔽_r^{4t×d_r}`, and the uncapped mask has law `𝒟_{τ_r}^{d_r}`. Replace the mask by zero
above `w_r`. In the random view replace `A_r f_r + x` by an independent uniform vector in
`𝔽_r^{4t}`. The simulator, matrix, mask and uniform vector use independent randomness. The rate
`τ_r` is the least integral power of two at least `(r/(r-1)) n_r^{-δ'}` (`def:params`).

The two views are nonuniformly indistinguishable, with advantage zero if a setup test fails. A
simulator is a strict polynomial-time machine with polynomially bounded advice (L1), and `x` is
read from its output modulo `r` with zero padding to `4t` coordinates. Where the tests fail the two
input laws coincide.

For the unclipped mask the clipping event `wt(f) > w_r` has probability at most
`(e/4)^(d_r τ̄_r)` wherever the tests pass, with `τ̄_r = (1 - 1/r) τ_r` (`tauBar`). The bound is
negligible with value zero wherever a setup test fails. -/
def lem_mask_hybrid : Prop :=
  ∀ (εD δ εL : ℝ) (α θ δ' : ℚ), IsTemplate εD δ εL α θ δ' → LPNAssumption εL δ →
  ∀ (r : ℕ → ℕ) [∀ lam, NeZero (r lam)],
    (∀ lam, SetupTests α θ δ' lam → r lam ∈ (params α θ δ' lam).Rlist) →
    (∀ Sim : (ℕ × List Bool) × List Bool → ProbComp (List Bool × List ℕ),
      IsPPTOn encAdvisedInput (encProd encBits (encList encNat)) Sim →
      ∀ simAdvice : ℕ → List Bool, PolynomiallyBounded (fun lam => (simAdvice lam).length) →
        NonuniformlyIndistinguishable
          (fun lam => if SetupTests α θ δ' lam then
              maskRealWord (r lam) (4 * (params α θ δ' lam).t)
                ((params α θ δ' lam).d (r lam)) ((params α θ δ' lam).tau (r lam))
                ((params α θ δ' lam).w (r lam)) (ProbComp.eval (Sim ((lam, simAdvice lam), [])))
            else maskRandomWord (r lam) (4 * (params α θ δ' lam).t)
                ((params α θ δ' lam).d (r lam)) (ProbComp.eval (Sim ((lam, simAdvice lam), []))))
          (fun lam => maskRandomWord (r lam) (4 * (params α θ δ' lam).t)
            ((params α θ δ' lam).d (r lam)) (ProbComp.eval (Sim ((lam, simAdvice lam), []))))) ∧
    (∀ lam, SetupTests α θ δ' lam →
      Pr[replacementNoiseVec (r lam) ((params α θ δ' lam).tau (r lam))
            ((params α θ δ' lam).d (r lam)),
          {f | (params α θ δ' lam).w (r lam) < hammingNorm f}] ≤
        (Real.exp 1 / 4) ^
          (((params α θ δ' lam).d (r lam) : ℝ) * tauBar (r lam) ((params α θ δ' lam).tau (r lam)))) ∧
    Negligible fun lam =>
      if SetupTests α θ δ' lam then
        Real.toNNReal ((Real.exp 1 / 4) ^
          (((params α θ δ' lam).d (r lam) : ℝ) * tauBar (r lam) ((params α θ δ' lam).tau (r lam))))
      else 0

end LevelledHE.Statements

end
