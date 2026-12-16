module

public import LevelledHE.Defs.Chain

/-!
# `lem:chain`

`lem:chain`, paper-v2 p1_security.tex at f8b6d4a6. Decision L13′ represents
the chain by an identity of laws for capped and exact draws. The proof
of `thm:levelled-secure` supplies the structural property of secret use
through the polynomial-time simulator for each kind of hybrid step.
-/

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib

/-- `lem:chain`, paper-v2 p1_security.tex at f8b6d4a6. The law of the view
`(pk, evk, Enc(pk, b))` agrees with `chainView` under capped draws and
under exact draws (`lem:samplers`(f)). The latter program draws the
challenge under `M_0` first after the moduli, then for each layer the
`4t` encryptions under `N_{ι,0}` of the bits of `D_{M_ι}`, then each
transition's masked exponents followed by its `J` monomial encryptions.

The identity includes the probability mass of the clear and dummy
outcomes. At passing setups, if the event `evk = .key _` has positive
mass, conditioning both equal laws on that event gives equal laws
of the well-formed view. Only the two sampler laws in `lem:samplers`(f)
are asserted.

Decision L13′ keeps this identity of laws. The structural claim that each
secret is used only by the values it hides and to form the next group,
apart from the modulus formed by a factor pair, belongs to the hybrid simulators
in the proof of `thm:levelled-secure`. They must reconstruct the rest of the
view while the replaced secret is unavailable. The factors of `M_L`
have no successor group. -/
def lem_chain : Prop :=
  ∀ (S : LevelledSetup) (lam L : ℕ) (b : Bool),
    ProbComp.eval (DrawComp.run (S.view lam L b)) =
      ProbComp.eval (DrawComp.run (S.chainView lam L b)) ∧
    DrawComp.exactEval (S.view lam L b) = DrawComp.exactEval (S.chainView lam L b)

end LevelledHE.Statements

end
