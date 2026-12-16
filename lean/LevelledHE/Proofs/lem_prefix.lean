module

public import LevelledHE.Statements.lem_prefix
public import LevelledHE.Proofs.lem_amplification
public import LevelledHE.Proofs.lem_param_asymptotics
public import LevelledHE.Lib.Reductions.Prefix
import LevelledHE.Lib.Assumptions.Noise

/-! An inverse-polynomial prefix gap gives a single advised LPN test of constant advantage. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter Lib.Reductions
open scoped NNReal

private theorem ampSamples_eval (n : ℕ) :
    (Polynomial.C 256 * Polynomial.X ^ 8 : Polynomial ℕ).eval n = ampSamples n := by
  simp [ampSamples, mul_pow]

theorem lem_prefix : Statements.lem_prefix := by
  classical
  intro εD δ εL α θ δ' hT hLPN r inst hr advice hadvice run hrun
  obtain ⟨time, htime, hmachine⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hrun
  let A : AdvisedTest := ⟨run, time, hmachine⟩
  let n := fun lam => (params α θ δ' lam).n (r lam)
  obtain ⟨hnpoly, hrpoly, hnt, hdom, hdomL, hrlog, hsetup⟩ :=
    prefix_parameter_growth lem_param_asymptotics hT r hr
  obtain ⟨S, hSpoly, hS⟩ := prefix_sizeAtMostOn A htime r n hrpoly hnpoly advice hadvice
  obtain ⟨π, B, amplifierAdvice, hamp⟩ := lem_amplification A
  unfold LPNAssumption at hLPN
  let m : Polynomial ℕ := Polynomial.C 256 * Polynomial.X ^ 8
  have hm (n : ℕ) : m.eval n = ampSamples n := ampSamples_eval n
  obtain ⟨n₀, hhard⟩ := hLPN B m
  apply negligible_of_eventually_le_inv_pow
  intro k
  let SB := fun lam : ℕ => π.eval (n lam) * (lam ^ k) ^ 4 * (S lam + 1)
  have hπ : PolynomiallyBounded (fun lam => π.eval (n lam)) :=
    (PolynomiallyBounded.polynomial_eval π).comp hnpoly
  have hSB : PolynomiallyBounded SB := by
    dsimp only [SB]
    fun_prop
  obtain ⟨q, hq⟩ := hSB
  filter_upwards [hq, eventually_pow_le_two_rpow hdomL q, eventually_ampDelta_lt hnpoly hnt hdom k q,
    eventually_exp_prefix_le hdom k, hnt.eventually_ge_atTop n₀, hnt.eventually_ge_atTop 16,
    hsetup, hrlog, eventually_gt_atTop 0]
    with lam hq hbudget hsmall hexp hn₀ hn16 htests hlog hpos
  let p := params α θ δ' lam
  let τ := p.tau (r lam)
  let η := (n lam : ℝ) ^ (-δ)
  let τη := (r lam : ℝ) * η / ((r lam : ℝ) - 1)
  let γ := ((lam : ℝ) ^ k)⁻¹
  have hγ : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hpos))
  change (A.advantage lam (advice lam)
    (if SetupTests α θ δ' lam then prefixRealWord (r lam) (n lam) τ
      else prefixRandomWord (r lam) (n lam))
    (prefixRandomWord (r lam) (n lam)) : ℝ) ≤ γ
  rw [AdvisedTest.advantage, Sanity.Amplifier.advantage_guardedPrefixWords, ite_eq_left htests]
  by_contra! hgap
  have hrmem := hr lam htests
  obtain ⟨hprime, hrne⟩ := prime_and_ne_two_of_mem_Rlist hrmem
  have : Fact (r lam).Prime := ⟨hprime⟩
  have hr2 := hprime.two_le
  have hτ : τ ≤ 1 / 8 := (htests.tau_lt (r lam) hrmem).le
  obtain ⟨hη, -, hτη0, hτητ, hτbar⟩ :=
    params_replacement_rate hT hr2 (Nat.le_trans (by decide : 1 ≤ 16) hn16) hτ
  have hLS : (lam : ℝ) ≤ (S lam : ℝ) := by exact_mod_cast (hS lam).1
  let a := amplifierAdvice (r lam) (n lam) lam (ampReps (n lam) γ) (ampTrials γ)
    (ampThreshold (n lam) γ) (ampTopUpCutoff (n lam) τη τ) (advice lam)
  obtain ⟨s, hsBound, hsSize, -, hsAdv⟩ :=
    hamp (r lam) hrne (n lam) hn16 hlog τη τ hτη0 hτητ hτ hτbar γ hγ hγ1 hexp lam
      (advice lam) (S lam : ℝ) hgap.le hLS (hS lam).2
  have hsup : s ≤ (lam : ℝ) ^ q := by
    refine hsBound.trans ?_
    have heq :
        ((π.eval (n lam) : ℕ) : ℝ) * γ⁻¹ ^ 4 * ((S lam : ℝ) + 1) = (SB lam : ℝ) := by
      change ((π.eval (n lam) : ℕ) : ℝ) * (((lam : ℝ) ^ k)⁻¹)⁻¹ ^ 4 *
        ((S lam : ℝ) + 1) = (SB lam : ℝ)
      rw [inv_inv]
      push_cast [SB]
      rfl
    rw [heq]
    exact_mod_cast hq
  have hsize : B.SizeAtMostOn (n lam) a
      (Set.range (encLPNInput (r lam) (ampSamples (n lam)) (n lam)))
      ((2 : ℝ) ^ ((n lam : ℝ) ^ εL)) :=
    ⟨hsSize.1.trans (hsup.trans hbudget), fun x hx => (hsSize.2 x hx).trans (hsup.trans hbudget)⟩
  have hηNoise : lpnNoise (r lam) η = replacementNoise (r lam) τη :=
    Lib.Assumptions.lpnNoise_eq_replacementNoise (r lam) hr2 hη
      (hτητ.trans (hτ.trans (by norm_num)))
  let Q (samples : ℕ) : Prop :=
    B.SizeAtMostOn (n lam) a (Set.range (encLPNInput (r lam) samples (n lam)))
        ((2 : ℝ) ^ ((n lam : ℝ) ^ εL)) →
      (LWE.advantage (PMF.uniformOfFintype (Fin (n lam) → ZMod (r lam)))
        (PMF.pi fun _ : Fin samples => lpnNoise (r lam) η)
        (fun M v => B.atSize (n lam) a (encLPNInput (r lam) samples (n lam) (M, v))) : ℝ) ≤ 1 / 2
  have hEval : Q (m.eval (n lam)) := hhard (n lam) hn₀ (r lam) hprime hrne hlog a
  have hAmp : Q (ampSamples (n lam)) := hm (n lam) ▸ hEval
  have hadv := hAmp hsize
  rw [hηNoise] at hadv
  rw [LWE.advantage, Game.coe_advantage] at hadv
  have hsign := (le_abs_self _).trans hadv
  change (95 / 100 : ℝ) - ampDelta (r lam) (n lam) γ s ≤ _ at hsAdv
  have hδamp := hsmall (r lam) hr2 s hsup
  change ampDelta (r lam) (n lam) γ s < 45 / 100 at hδamp
  unfold replacementNoiseVec at hsAdv
  linarith only [hsAdv, hsign, hδamp]

end LevelledHE

end
