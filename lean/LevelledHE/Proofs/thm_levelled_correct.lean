module

public import LevelledHE.Statements.thm_levelled_correct
public import LevelledHE.Lib.Correct.Bounds
public import LevelledHE.Lib.Correct.Error
public import LevelledHE.Proofs.lem_efficiency
public import LevelledHE.Proofs.lem_lanes
public import LevelledHE.Proofs.lem_param_asymptotics
public import LevelledHE.Proofs.lem_samplers
public import LevelledHE.Sanity.Width

/-! Proof of `thm_levelled_correct` from fixed-key correctness and the sampler bounds. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Crypto Filter Lib.Correct

theorem thm_levelled_correct : Statements.thm_levelled_correct := by
  intro εD δ εL hδ hδ1 hεD hεL S hTemplate hGen
  obtain ⟨_, _, _, _, _, _, _, _, hGamma, _, _, _, hTests, _⟩ :=
    lem_param_asymptotics εD δ εL S.alpha S.theta S.delta' hTemplate
  have hdecay := correctnessBound_eventually_le S hGamma
  have hbound (lam L : ℕ) (C : Σ ℓ, Circuit nandSignature ℓ 1)
      (μ : Fin C.1 → Bool) (hdepth : C.2.depth ≤ L) :
      ((S.correctnessError lam L C μ).succProbability : ℝ) ≤ (L + 1) * correctnessBound S lam := by
    by_cases h : S.Tests lam
    · exact (correctnessError_le lem_lanes lem_samplers S hGen lam L h C μ hdepth).trans
        (dummy_add_lanes_le S lam L)
    · rw [correctnessError_zero S lam L h C μ, NNReal.coe_zero]
      exact mul_nonneg (by positivity) (correctnessBound_nonneg S lam)
  obtain ⟨widthThreshold, hwidth⟩ :=
    Sanity.Width.width_bound S.alpha S.theta S.delta' hTemplate.one_le_theta
  exact ⟨⟨hbound, eventually_atTop.mp hdecay⟩,
    fun lam h L C μ _ => correctnessError_zero S lam L h C μ,
    fun L hL C μ hdepth => negligible_of_le_correctnessBound S hdecay L hL
      (fun lam => hbound lam (L lam) (C lam) (μ lam) (hdepth lam)),
    fun lam _ keys _ C _ cs c' hc' => eval_length S lam keys.evk C cs c' hc',
    ⟨widthThreshold, fun lam h => (hwidth lam h).1⟩, keyGen_secret_width S,
    lem_efficiency εD δ εL hδ hδ1 hεD hεL S hTemplate hGen, eventually_atTop.mp hTests⟩

end LevelledHE

end
