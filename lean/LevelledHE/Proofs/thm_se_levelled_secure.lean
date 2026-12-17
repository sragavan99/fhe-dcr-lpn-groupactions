module

public import LevelledHE.Statements.thm_se_levelled_secure
public import LevelledHE.Lib.SESecurity.Bounds
public import LevelledHE.Lib.SESecurity.ViewFormat
public import LevelledHE.Proofs.lem_se_chain
public import LevelledHE.Proofs.lem_se_ideal
public import LevelledHE.Proofs.lem_se_hybrid_step
public import LevelledHE.Proofs.lem_se_instance
public import LevelledHE.Proofs.lem_se_tests
public import LevelledHE.Proofs.lem_se_uniform_sampler
import CslibFrontier.Crypto.Negligible.Dyadic

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Lib.SESecurity SE Turing.MultiTapeTM
open scoped NNReal

theorem thm_se_levelled_secure : Statements.thm_se_levelled_secure := by
  intro P ε hε hε' hDDH
  have hBounds := levelled_security_bounds lem_se_chain lem_se_ideal lem_se_hybrid_step
    lem_se_instance lem_se_tests lem_se_uniform_sampler P ε hε hε' hDDH
  refine ⟨hBounds, fun L hL => ?_⟩
  dsimp only
  have hSecure (hP : P.NegligibleErrors ∨ P.IsUniform) : Encryption.NonuniformINDCPAOn
      (fun _ _ _ _ => true) encBool
      (fun lam => levelledRawKeyGenWord P lam (L lam)) levelledRawEncWord := by
    apply levelledRaw_indcpa_of_fixed_bits lem_se_chain
    intro advice hAdvice F hF
    obtain ⟨A, hRun, hA⟩ := exists_advisedTest_for_PPT hF lem_se_tests lem_se_chain P L hL advice hAdvice
    obtain ⟨_, hPrime, hUniform⟩ := hBounds L hL A advice hA
    change Negligible (fun lam => Game.advantage
      (distinguishingGame (levelledViewLaw P lam (L lam) false) (fun word => F ((lam, advice lam), word)))
      (distinguishingGame (levelledViewLaw P lam (L lam) true) (fun word => F ((lam, advice lam), word))))
    rw [← hRun]
    change Negligible (fun lam => levelledAdvantage P A lam (L lam) (advice lam))
    rcases hP with hErrors | hUnif
    · have hExp := negligible_exponential_residual lem_se_instance hε hε'
      have hδ := hErrors.1.const_mul 4
      have he := hErrors.2.const_mul 2
      apply negligible_of_eventually_le ((hδ.add he).add hExp)
      filter_upwards [hPrime] with lam hlam
      apply NNReal.coe_le_coe.mp
      simp only [Pi.add_apply]
      push_cast
      have hd := Real.le_coe_toNNReal (P.delta (SE.params lam).t)
      have he := Real.le_coe_toNNReal (P.epsilon (SE.params lam).t)
      have hr := Real.le_coe_toNNReal ((2 : ℝ) ^ (-seddhExponent ε (SE.params lam).ell / 3))
      linarith only [hlam, hd, he, hr]
    · exact (hUniform hUnif).1
  exact ⟨fun he => hSecure (.inl he), fun hu => hSecure (.inr hu)⟩

end LevelledHE

end
