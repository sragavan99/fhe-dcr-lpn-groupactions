module

public import LevelledHE.Statements.lem_se_efficiency

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability
open LevelledHE.SE

/-- `thm:se-levelled-correct`, short-exponent write-up s9_levelled.tex at a7d4e8d8.
The all-coins bound uses the sampler's failure and collision terms on its set of bit
lengths. The clear branch has no error, and the uniform instance has its bound at every
parameter. The compactness, secret formats and algorithm clocks for Definition 4.1(ii) and
(iii) concern the raw algorithms. The corresponding fields for the D6 wrapper appear in
`thm_se_levelled`. If the sampler errors are negligible, the wrapper is correct at any arity. -/
def thm_se_levelled_correct : Prop :=
  ∀ P : PrimeSampler, (∃ t₁, P.CoversFourthPowersFrom t₁) →
    LevelledCorrectnessBounds P ∧
    (∀ lam evk C cs, ∀ c ∈
      (ProbComp.eval (SE.DrawComp.run (levelledEval lam evk C cs))).support,
      let p := SE.params lam
      (SE.SetupTests lam → c.length = 8 * p.t * p.nu ∧ c.length < 2 ^ 17 * p.v ^ 6) ∧
      (¬ SE.SetupTests lam → c.length = 1)) ∧
    (∀ lam L, ∀ keys ∈ (ProbComp.eval (SE.keyGen P lam L)).support,
      (¬ SE.SetupTests lam → keys.sk.length = 0) ∧
      (SE.SetupTests lam →
        (keys = LevelledKeys.dummy ∧ keys.sk.length = 1) ∨
        (keys.sk.headD false = true ∧ keys.sk.length = 1 + 4 * (SE.params lam).t + (SE.params lam).ell))) ∧
    (∃ p : Polynomial ℕ, LevelledEfficiencyBounds P p) ∧
    (P.NegligibleErrors → (levelledScheme P).AnyArityCorrect)

end LevelledHE.Statements

end
