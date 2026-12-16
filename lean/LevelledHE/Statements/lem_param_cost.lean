module

public import LevelledHE.Defs.LevelledMachines
public import LevelledHE.Defs.Template

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Encoding Turing.MultiTapeTM

/-- `lem:param-cost`, paper-v2 app_params.tex at f625dadd.
One polynomial in `v = ⌈log₂(λ+2)⌉` bounds the listed integers, uniformly over the primes in
`ℛ`, and the deterministic machine computing the parameter table from unary `v` (D5).
The table includes the test verdict and dictionary size `J`. The bound on `ν_L` holds for every
depth and every security parameter, including when the tests fail. -/
def lem_param_cost : Prop :=
  ∀ (εD δ εL : ℝ) (α θ δ' : ℚ), IsTemplate εD δ εL α θ δ' →
    ∃ p : Polynomial ℕ,
      (∀ lam : ℕ,
        let P := params α θ δ' lam
        let π := P.toTransitionParams
        let bound := p.eval (logLam lam)
        (∀ x ∈ [P.t, P.Kstar, P.T, P.y, P.y', P.Rlist.length, P.nstar, numVars π,
            P.Gamma, P.H, B0 π, P.nu], x ≤ bound) ∧
        (∀ r ∈ P.Rlist, ∀ x ∈ [r, P.n r, P.d r, P.w r, P.W r], x ≤ bound) ∧
        (∀ L : ℕ, nuL lam L ≤ 8192 * (L + logLam lam ^ 2 + 1))) ∧
      (∀ nandGen identGen,
        let S : LevelledSetup := ⟨α, θ, δ', nandGen, identGen⟩
        ∃ f : ℕ → ParamTable, (∀ lam, f (logLam lam) = S.paramTable lam) ∧
          DetTimedOn encUnary encParamTable f (fun _ : Unit => Set.univ) (fun _ v => p.eval v))

end LevelledHE.Statements

end
