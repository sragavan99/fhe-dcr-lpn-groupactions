module

public import LevelledHE.Statements.lem_mask_hybrid
public import LevelledHE.Proofs.lem_chernoff
public import LevelledHE.Proofs.lem_param_asymptotics
public import LevelledHE.Proofs.lem_prefix
public import LevelledHE.Lib.Reductions.Mask
public import LevelledHE.Lib.Reductions.MaskTail

/-! The mask hybrid follows by keeping the first `4 * t` prefix rows and applying the cap bound. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter Lib.Reductions
open scoped NNReal

theorem lem_mask_hybrid : Statements.lem_mask_hybrid := by
  classical
  intro εD δ εL α θ δ' hT hLPN r inst hr
  have htail := fun lam hsetup => params_mask_weight_tail lem_chernoff hsetup (hr lam hsetup)
  have hnegl := negligible_params_mask_weight_bound lem_param_asymptotics hT r hr
  refine ⟨?_, htail, hnegl⟩
  intro Sim hSim simAdvice hsim advice hadv A hA
  obtain ⟨W, hW, hgames⟩ := exists_maskReduction hSim hA
  let n := fun lam => (params α θ δ' lam).n (r lam)
  let k := fun lam => 4 * (params α θ δ' lam).t
  let τ := fun lam => (params α θ δ' lam).tau (r lam)
  let w := fun lam => (params α θ δ' lam).w (r lam)
  let sim := fun lam => ProbComp.eval (Sim ((lam, simAdvice lam), []))
  let adv := fun lam x => A ((lam, advice lam), x)
  let redAdvice := fun lam => encMaskReductionAdvice (r lam, k lam, simAdvice lam, advice lam)
  let red := fun lam x => W ((lam, redAdvice lam), x)
  obtain ⟨hn, hpolyR, -, -, -, -, hsetup⟩ :=
    prefix_parameter_growth lem_param_asymptotics hT r hr
  have hk : PolynomiallyBounded k := by
    have hwidth : PolynomiallyBounded (fun lam => 2 * n lam + 1) := by fun_prop
    exact hwidth.mono (hsetup.mono (fun lam htests => htests.four_t_le (r lam) (hr lam htests)))
  have hrsize : PolynomiallyBounded (fun lam => (r lam).size) :=
    hpolyR.mono_of_le (fun _ => Nat.size_le.mpr Nat.lt_two_pow_self)
  have hp : PolynomiallyBounded (fun lam => (redAdvice lam).length) := by
    simp only [redAdvice, encMaskReductionAdvice, length_encProd, encNat_apply, Nat.size_eq_bits_len,
      encUnary_apply, List.length_replicate, encBits_apply]
    fun_prop
  have hpre := lem_prefix εD δ εL α θ δ' hT hLPN r hr redAdvice hp W hW
  apply negligible_of_le (hpre.add hnegl)
  intro lam
  change Game.advantage
      (distinguishingGame (if SetupTests α θ δ' lam then
          maskRealWord (r lam) (k lam) (4 * n lam + 1) (τ lam) (w lam) (sim lam)
        else maskRandomWord (r lam) (k lam) (4 * n lam + 1) (sim lam)) (adv lam))
      (distinguishingGame (maskRandomWord (r lam) (k lam) (4 * n lam + 1) (sim lam)) (adv lam)) ≤
    Game.advantage
      (distinguishingGame (if SetupTests α θ δ' lam then
          prefixRealWord (r lam) (n lam) (τ lam) else prefixRandomWord (r lam) (n lam)) (red lam))
      (distinguishingGame (prefixRandomWord (r lam) (n lam)) (red lam)) +
    (if SetupTests α θ δ' lam then Real.toNNReal
      ((Real.exp 1 / 4) ^ (((4 * n lam + 1 : ℕ) : ℝ) * tauBar (r lam) (τ lam))) else 0)
  by_cases htests : SetupTests α θ δ' lam
  · simp only [htests, ↓reduceIte]
    have hpref : k lam ≤ 2 * n lam + 1 := htests.four_t_le (r lam) (hr lam htests)
    obtain ⟨hreal, hrand⟩ := hgames (r lam) (n lam) (k lam) hpref (τ lam)
      lam (simAdvice lam) (advice lam)
    change distinguishingGame (prefixRealWord (r lam) (n lam) (τ lam)) (red lam) =
      distinguishingGame (Sanity.Hybrids.uncappedMaskRealWord (r lam) (k lam)
        (4 * n lam + 1) (τ lam) (sim lam)) (adv lam) at hreal
    change distinguishingGame (prefixRandomWord (r lam) (n lam)) (red lam) =
      distinguishingGame (maskRandomWord (r lam) (k lam) (4 * n lam + 1) (sim lam)) (adv lam) at hrand
    rw [hreal, hrand]
    let capped := distinguishingGame (maskRealWord (r lam) (k lam) (4 * n lam + 1)
      (τ lam) (w lam) (sim lam)) (adv lam)
    let bare := distinguishingGame (Sanity.Hybrids.uncappedMaskRealWord (r lam) (k lam)
      (4 * n lam + 1) (τ lam) (sim lam)) (adv lam)
    let random := distinguishingGame (maskRandomWord (r lam) (k lam) (4 * n lam + 1) (sim lam)) (adv lam)
    have hbound : Game.advantage capped bare ≤ Real.toNNReal
        ((Real.exp 1 / 4) ^ (((4 * n lam + 1 : ℕ) : ℝ) * tauBar (r lam) (τ lam))) := by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg (by positivity) _)]
      exact (maskCapping_advantage_le (r lam) (k lam) (4 * n lam + 1)
        (w lam) (τ lam) (sim lam) (adv lam)).trans (htail lam htests)
    exact (Game.advantage_triangle capped bare random).trans
      ((add_le_add hbound le_rfl).trans_eq (add_comm _ _))
  · simp only [htests, ↓reduceIte, Game.advantage_self, add_zero, le_refl]

end LevelledHE

end
