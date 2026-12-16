module

public import LevelledHE.Statements.rem_implies_kdm
public import LevelledHE.Lib.KDM.DigitSecurity
public import LevelledHE.Lib.KDM.Decay
public import LevelledHE.Lib.KDM.Simulation
public import LevelledHE.Proofs.lem_admissible
public import LevelledHE.Proofs.lem_samplers
public import LevelledHE.Proofs.lem_derived_bits
public import LevelledHE.Lib.MajorityAlt.CycleClock
public import LevelledHE.Lib.MajorityAlt.ReductionTime
public import LevelledHE.Proofs.lem_prime_counts
public import LevelledHE.Proofs.lem_param_asymptotics
public import LevelledHE.Proofs.lem_paillier

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability

private theorem kdm_distinguishingGame_eq {α θ δ' : ℚ} {lam : ℕ}
    {T U : List Bool → ProbComp Bool}
    (h : ∀ w ∈ (keyCycleGame α θ δ' lam false).support ∪ (keyCycleGame α θ δ' lam true).support,
      (T w).eval = (U w).eval) (b : Bool) :
    distinguishingGame (keyCycleGame α θ δ' lam b) T =
      distinguishingGame (keyCycleGame α θ δ' lam b) U := by
  simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
  apply PMF.bind_congr_on_support
  intro w hw
  exact h w (by cases b; exact Or.inl hw; exact Or.inr hw)

theorem rem_implies_kdm : Statements.rem_implies_kdm := by
  obtain ⟨adviceCost, htime⟩ :=
    Lib.MajorityAlt.kdm_reduction_time lem_samplers lem_paillier lem_admissible
  refine ⟨adviceCost, ?_⟩
  intro εD δ εL α θ δ' _ _ _ _ h
  obtain ⟨π₄, htime⟩ := htime εD δ εL α θ δ' h
  have hcon (A : AdvisedTest) : ∃ B B' : AdvisedTest,
      ∀ lam, SetupTests α θ δ' lam → ∀ (a : List Bool) (S : ℝ),
        let P := params α θ δ' lam
        let t := P.t
        A.SizeAtMostOn lam a {w | w.length = 4 * t * (4 * t + 2)} S →
        let inputs := (keyCycleGame α θ δ' lam false).support ∪
          (keyCycleGame α θ δ' lam true).support
        let overhead : ℝ := ((π₄.eval lam : ℕ) : ℝ) + (adviceCost * a.length : ℕ)
        let adv : ℝ := A.advantage lam a (exbGame α θ δ' lam false) (exbGame α θ δ' lam true)
        B.SizeAtMostOn lam a inputs (S + overhead) ∧
        adv ≤ (keyCycleAdvantage α θ δ' lam (B.atSize lam a) : ℝ) +
          2 * (8 * (t : ℝ) / P.Xi + exbSamplingError P 0) ∧
        B'.SizeAtMostOn lam a inputs (2 * S + overhead) ∧
        (1 - 8 * (t : ℝ) / P.Xi) * adv ^ 2 ≤
          (keyCycleAdvantage α θ δ' lam (B'.atSize lam a) : ℝ) + 2 * exbSamplingError P 1 := by
    obtain ⟨B, B', hB⟩ := htime A
    refine ⟨B, B', fun lam htests a S hA => ?_⟩
    have ⟨hlinear, hquadratic, hrun⟩ := hB lam htests a S hA
    have h₁ := Lib.KDM.linear_reduction_advantage lem_samplers lem_paillier lem_admissible
      lem_derived_bits htests (A.atSize lam a)
    have h₂ := Lib.KDM.quadratic_reduction_advantage lem_samplers lem_paillier lem_admissible
      lem_derived_bits htests (A.atSize lam a)
    have hE₁ := fun b =>
      kdm_distinguishingGame_eq (fun w hw => (hrun w hw).1) b
    have hE₂ := fun b =>
      kdm_distinguishingGame_eq (fun w hw => (hrun w hw).2) b
    dsimp only
    refine ⟨hlinear, ?_, hquadratic, ?_⟩
    · rw [keyCycleAdvantage, hE₁ false, hE₁ true]
      exact h₁
    · rw [keyCycleAdvantage, hE₂ false, hE₂ true]
      exact h₂
  have hdecay := Lib.KDM.loss_eventually_le lem_param_asymptotics lem_prime_counts h
  refine ⟨⟨π₄, hcon⟩, Filter.eventually_atTop.mp hdecay, ?_, ?_⟩
  · intro hcyc
    have hθ : 0 < (θ : ℝ) := by
      have hθ₁ : (1 : ℝ) ≤ θ := by exact_mod_cast h.one_le_theta
      linarith only [hθ₁]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, htests, _⟩ :=
      lem_param_asymptotics εD δ εL α θ δ' h
    have hbits := Lib.MajorityAlt.exb_secure_of_squared_reduction hθ htests
      (hdecay.mono fun _ hb => hb.2) adviceCost π₄ (fun A => by
        obtain ⟨_, B', hB'⟩ := hcon A
        refine ⟨B', fun lam hpass a S hA => ?_⟩
        exact (hB' lam hpass a S hA).2.2) hcyc
    exact ⟨hbits, fun width hwidth =>
      Lib.KDM.digit_indistinguishable lem_samplers lem_paillier h.one_le_theta hbits width hwidth⟩
  · intro lam htests
    dsimp only
    intro N _ hN
    have ht : 64 ≤ (params α θ δ' lam).toTransitionParams.t := htests.t_ge
    refine ⟨fun width hw => Lib.KDM.digitWidth_le_modulus (by omega : 1 ≤ (params α θ δ' lam).toTransitionParams.t) hN hw, ?_⟩
    intro width hw hwidth
    exact ⟨fun ρ j => Lib.KDM.exbDigit_plaintext lem_paillier (by omega : 3 ≤ (params α θ δ' lam).toTransitionParams.t) hN hw hwidth ρ j,
      Lib.KDM.exbDigit_uniform hw⟩

end LevelledHE

end
