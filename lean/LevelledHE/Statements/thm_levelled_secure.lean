module

public import LevelledHE.Defs.LevelledMachines
public import LevelledHE.Defs.Assumptions
public import LevelledHE.Defs.Template

/-!
# `thm:levelled-secure`

`thm:levelled-secure`, paper-v2 p1_security.tex at f8b6d4a6. The public
word contains both the public and evaluation keys.
-/

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Crypto Turing.MultiTapeTM

/-- `thm:levelled-secure`, paper-v2 p1_security.tex at f8b6d4a6.
At a template for `(ε_D, δ, ε_L)`, under `asm:dcr` and `asm:lpn`, the
levelled construction is IND-CPA secure with the evaluation key public
for every polynomially bounded depth family `L` (D4).

`keyGenWord` supplies the public word encoding `(pk, evk)` and
`encWord` uses its `pk`. In the advised bit-message game (L1), an
adversary chooses two bits after seeing the public word. The fixed
pair `(0, 1)` is a choice it can make. For the converse reduction,
equal chosen bits give equal laws, and the guess is complemented on
the choice `(1, 0)` to recover its sign in the fixed-pair difference.
The lane-circuit generators of `LevelledSetup` affect evaluation,
which the security game never invokes.

The displayed exponent positivity hypotheses follow from `IsTemplate`.
The proof uses both sampler laws and the polynomial-time simulators of
`lem:mask-hybrid` and `lem:paillier-hybrid` along `lem:chain`. Its
hardness hypotheses are precisely `asm:dcr` and `asm:lpn`. -/
def thm_levelled_secure : Prop :=
  ∀ εD δ εL : ℝ, 0 < δ → δ < 1 → 0 < εD → 0 < εL →
  ∀ S : LevelledSetup, IsTemplate εD δ εL S.alpha S.theta S.delta' →
    DCRAssumption εD → LPNAssumption εL δ →
    ∀ L : ℕ → ℕ, PolynomiallyBounded L →
      Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool (S.keyGenWord L) S.encWord

end LevelledHE.Statements

end
