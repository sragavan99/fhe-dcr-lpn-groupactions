module

public import LevelledHE.Defs.SE.LevelledHybrids
public import LevelledHE.Defs.HE

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.SE Cslib Cslib.Crypto Turing.MultiTapeTM

/-- `thm:se-levelled-secure`, short-exponent write-up s10_security.tex at a7d4e8d8.
The fixed-bit advantage is at most `4δ(t) + 2ε(t)` plus a negligible residual on the sampler's
domain. When both sampler bounds are negligible, including for the uniform instance, the
chosen-bit game is IND-CPA secure. It uses the same key and encryption programs, with both
public words framed into its public key. These conclusions hold for every polynomially
bounded depth. -/
def thm_se_levelled_secure : Prop :=
  ∀ (P : PrimeSampler) (ε : ℝ), 2 / 3 < ε → ε < 1 → SEDDHAssumption P seT ε →
    LevelledSecurityBounds P ε ∧
    ∀ (L : ℕ → ℕ), PolynomiallyBounded L →
      let secure := Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool
        (fun lam => levelledRawKeyGenWord P lam (L lam)) levelledRawEncWord
      (P.NegligibleErrors → secure) ∧ (P.IsUniform → secure)

end LevelledHE.Statements

end
