module

public import LevelledHE.Defs.Levelled
public import CslibFrontier.Languages.Probabilistic.Notation

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Probability

/-- `lem:one-lane`, paper-v2 p1_levelled.tex at f8b6d4a6. Suppose the setup tests pass
at `λ`. Let `N_0, …, N_Γ` be moduli and, for each
`h < Γ`, fix a transition key from `N_h` to `N_{h+1}`. Let `𝓛` be a circuit with `Γ` levels, `4t`
inputs and gate count at most `H`, let `𝐱 ∈ {0,1}^{4t}`, and let `ĉ_0, …, ĉ_{4t-1}` be units modulo
`N_0²` such that `ĉ_i` encrypts `x_i` with phase error at most `1/(2N_*)`. Run `𝓛` slot by slot
along the transition keys on the input units, with lift coins drawn by the capped sampler of
`lem:samplers`. Then, except with probability less than `1/2048` over these coins, the unit of its
output wire has decoded bit `𝓛(𝐱)`.

`SetupTests` uses test (10), `3 H K_* V 2^{-t²} < 1/4096`. The circuit and all transition keys
are fixed before sampling the lane's lift coins with `DrawComp.run`. The first key exists because
`Γ = 9 ⌈log₂(64(t+1))⌉³ + 1` is positive, so `TransitionKey.Valid` makes `N_0` a modulus.
`EncryptsBit` includes the unit condition and the phase error bound. The failure event is the
complement of outputting a unit modulo `N_Γ²` with decoded bit `𝓛(𝐱)`. -/
def lem_one_lane : Prop :=
  ∀ (α θ δ' : ℚ) (lam : ℕ), SetupTests α θ δ' lam →
    ∀ (N : ℕ → ℕ) (keys : ℕ → TransitionKey (params α θ δ' lam).toTransitionParams),
      (∀ h < (params α θ δ' lam).Gamma,
        (keys h).Valid ∧ (keys h).pub.N = N h ∧ (keys h).pub.N' = N (h + 1)) →
    ∀ C : LeveledCircuit, C.WellFormed → C.levels = (params α θ δ' lam).Gamma →
      C.inputs = 4 * (params α θ δ' lam).t → C.width (params α θ δ' lam).Gamma = 1 →
      C.size ≤ (params α θ δ' lam).H →
    ∀ (x : List Bool) (inputs : List ℕ), x.length = 4 * (params α θ δ' lam).t →
      inputs.length = 4 * (params α θ δ' lam).t →
      (∀ i < 4 * (params α θ δ' lam).t, EncryptsBit (N 0) (inputs.getD i 0) (x.getD i false)
        (1 / (2 * Nstar (params α θ δ' lam).t))) →
      Pr[ProbComp.eval (DrawComp.run (laneRun (params α θ δ' lam).toTransitionParams
          (params α θ δ' lam).Gamma (fun h => (keys h).pub) C inputs)),
        {c | ¬ (IsUnit (c : ZMod (N (params α θ δ' lam).Gamma ^ 2)) ∧
          decodedBit (N (params α θ δ' lam).Gamma) c =
            (C.valuesAt x (params α θ δ' lam).Gamma).getD 0 false)}] < 1 / 2048

end LevelledHE.Statements

end
