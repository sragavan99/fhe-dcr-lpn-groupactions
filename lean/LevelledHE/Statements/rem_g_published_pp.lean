module

public import LevelledHE.Defs.G.DDH
public import LevelledHE.Defs.G.LevelledClassical

@[expose] public section

namespace LevelledHE.Statements

open G Cslib
open P2 (QuantumTest)

/-- `rem:g-published-pp`, paper-v3 g_setup.tex at 42f397fa (proposition).
Pointwise DDH implies sampled-description DDH. The levelled IND-CPA game also has negligible
advantage for polynomial-size tests when a valid description is published at each bit length
and used in place of Setup in key generation. The assertion holds at every positive exponent
and the published-description scheme is independent of the exponent. The paper's pointwise
bound at any larger exponent suffices for the Lean hypothesis, absorbing D7's translation
of guards on zero at a factor of at most 14 in size (L60). -/
def rem_g_published_pp : Prop :=
  ∀ (F : ActionFamily) (εA : ℝ), PointwiseDDH F εA →
    DDHAssumption F εA ∧
      ∀ (published : ℕ → List Bool) (depths : ℕ → ℕ),
        (∀ᶠ lam in Filter.atTop, F.ValidWord (G.params lam).b (published (G.params lam).b)) →
        PolynomiallyBounded depths →
        QuantumTest.EnsemblesIndistinguishable
          (fun lam => levelledINDCPALawWithDescription F (G.params lam) (depths lam)
            (published (G.params lam).b) false)
          (fun lam => levelledINDCPALawWithDescription F (G.params lam) (depths lam)
            (published (G.params lam).b) true)

end LevelledHE.Statements
