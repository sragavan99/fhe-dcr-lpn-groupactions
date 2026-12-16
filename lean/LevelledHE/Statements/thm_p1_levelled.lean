module

public import LevelledHE.Defs.Assumptions
public import LevelledHE.Defs.HE

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Cslib.Circuits LevelledHE LevelledHE.LevelledScheme

/-- `thm:p1-levelled`, paper-v2 intro.tex at f8b6d4a6. Under `asm:dcr` and `asm:lpn` at the
stated exponents, there exists a strict public-key levelled homomorphic encryption scheme for
Boolean circuits. `IsLevelledHE` supplies `def:lhe`, including uniform efficiency and advised
IND-CPA with the evaluation key public. `AnyArityCorrect` supplies (i) for every circuit of depth
at most a polynomially bounded `L`, with any number of inputs (L15). The sole computational
hypotheses are DCR and LPN, as used by the acyclic-chain proof in `p1_security.tex`.

The width bound (iii) has an absolute constant `B` (L20, `prelims.tex`) and a threshold `n₀`
that may depend on the parameters. By `FixedWidth` it also bounds fresh ciphertexts, and the
Lean witness uses the wrapper of `cons:levelled` described in D6. -/
def thm_p1_levelled : Prop :=
  -- one constant `B` for every parameter (the paper's convention: constants are absolute)
  ∃ B : ℝ,
  ∀ εD εL δ : ℝ, 0 < εD → 0 < εL → 0 < δ → δ < 1 → (1 - δ) / 2 < min εD εL →
    ∀ θ : ℚ, 1 ≤ θ → 1 / εD < θ → (θ : ℝ) < 2 / (1 - δ) →
    DCRAssumption εD → LPNAssumption εL δ →
    ∃ (E : LevelledScheme) (secretWidth ciphertextWidth : ℕ → ℕ),
      E.IsLevelledHE secretWidth ciphertextWidth ∧
      -- (i) of `thm:p1-levelled`, with any number of inputs.
      E.AnyArityCorrect ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        (ciphertextWidth n : ℝ) ≤ B * Real.logb 2 n ^ ((θ : ℝ) + 2)

end LevelledHE.Statements

end
