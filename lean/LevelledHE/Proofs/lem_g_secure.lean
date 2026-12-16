module

public import LevelledHE.Statements.lem_g_secure
public import LevelledHE.Proofs.lem_g_hybrid
public import LevelledHE.Proofs.lem_g_params
public import LevelledHE.Lib.GSecurity.Bounds
public import LevelledHE.Lib.GSecurity.Coupling

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Filter LevelledHE.G
open LevelledHE.Lib.GSecurity
open LevelledHE.P2 (QuantumTest)
open scoped ENNReal NNReal

private theorem conditionedView_closeTo_initialHybrid (F : ActionFamily) (p : Params) (L : ℕ)
    (hs : F.SetupSucceeds p.b) (hb : F.BoundsHoldAt p.b) (bit : Bool)
    (hlen : p.dictionaryList.length = p.J) :
    CloseTo (levelledConditionedView F p L bit) (levelledAveragedHybrid F p L 0 bit)
      (ENNReal.ofReal (levelledSamplingError p L)) := by
  unfold levelledConditionedView levelledAveragedHybrid
  apply CloseTo.bind_right
  intro desc hdesc
  obtain ⟨D, rfl, hD⟩ := conditionedSetup_support F hs hdesc
  simpa only [Option.bind_some, show F.description p.b D.pp = some D from hD] using
    publishedView_closeTo_initialHybrid F p L D hD (hb.2.1 D hD) bit hlen

private theorem levelled_view_advantage_bound (F : ActionFamily) (ε : ℝ)
    (hDDH : DDHAssumption F ε) (depths : ℕ → ℕ) (hd : PolynomiallyBounded depths)
    (A : QuantumTest.Family) (hA : QuantumTest.PolynomialSize A)
    (hfit : ∀ᶠ lam in atTop,
      QuantumTest.Fits (A lam).inputQubits
        (levelledINDCPALaw F (G.params lam) (depths lam) false) ∧
      QuantumTest.Fits (A lam).inputQubits
        (levelledINDCPALaw F (G.params lam) (depths lam) true)) :
    ∀ᶠ lam in atTop,
      let p := G.params lam
      let L := depths lam
      let delta := levelledSamplingError p L
      let pad := QuantumTest.padInput (A lam).inputQubits
      ((A lam).advantage ((levelledINDCPALaw F p L false).map pad)
        ((levelledINDCPALaw F p L true).map pad) : ℝ) ≤
        2 * delta + 2 * (L * p.J + 1) * (2 ^ (-ddhExponent p.b ε) + 2 * delta) := by
  obtain ⟨overhead, hhyb⟩ := lem_g_hybrid F depths hd
  have hbudget := ddhBudget_eventually_ge lem_g_params hDDH.1
    (hA.add (PolynomiallyBounded.polynomial_eval overhead))
  have hddh := lem_g_params.2.2.2.1.eventually hDDH.2
  filter_upwards [hhyb, hbudget, hddh, hfit, lem_g_params.2.2.2.2.2.2 F] with
    lam hhybrid hsize ⟨hsetup, hddh⟩ hfits hF
  dsimp only at hhybrid ⊢
  let p := G.params lam
  let L := depths lam
  have hj : p.dictionaryList.length = p.J := (lem_g_params.1 lam).2.2.2.2
  have hsteps : levelledHybridCount p L = L * p.J + 1 := by simp only [levelledHybridCount, hj]
  rw [advantage_eq_framedGame]
  apply (NNReal.coe_le_coe.mpr (levelledINDCPA_advantage_le_conditioned F p L hsetup (A lam))).trans
  have hstepsR : (levelledHybridCount p L : ℝ) = (L : ℝ) * p.J + 1 := by exact_mod_cast hsteps
  rw [← hstepsR]
  apply twoBitHybrid_bound (A lam) (levelledConditionedView F p L)
    (fun k => levelledAveragedHybrid F p L k) (levelledHybridCount p L) (samplingError_nonneg p L)
    (fun bit => conditionedView_closeTo_initialHybrid F p L hsetup hF bit hj)
    (finalAveragedHybrid_bit_independent F p L)
  intro bit k hk
  have hk' : k ≤ L * p.dictionaryList.length := by
    simpa only [levelledHybridCount, Nat.lt_succ_iff] using hk
  obtain ⟨step, hstep⟩ := hybridStep_of_index hk'
  have fitk (D : GroupAction p.b) (hD : F.ValidDescription D) (cut : ℕ) :
      QuantumTest.Fits (A lam).inputQubits (levelledHybridLaw p L D cut bit) := by
    have hfitView : QuantumTest.Fits (A lam).inputQubits (levelledINDCPALaw F p L bit) :=
      match bit with
      | false => hfits.1
      | true => hfits.2
    exact fits_hybrid_of_fits_published F p L D D hD hD cut bit
      (fits_published_of_fits_view F p L D hD bit hfitView)
  obtain ⟨B, hwidth, hBsize, _, _, hBapprox⟩ :=
    hhybrid bit step (A lam) fun D hD => ⟨fitk D hD _, fitk D hD _⟩
  have hreal := avgHybrid_acceptance_close F p L step.index hsetup bit (A lam) B
    (fun D => ddhRealAt D) (fun D hD => (hBapprox D hD).1)
  have hrandom := avgHybrid_acceptance_close F p L (step.index + 1) hsetup bit (A lam) B
    (fun D => ddhRandomAt D) (fun D hD => (hBapprox D hD).2)
  have hddh' := hddh B hwidth ((show (B.size : ℝ) ≤ (A lam).size + overhead.eval lam by
    exact_mod_cast hBsize).trans (by exact_mod_cast hsize))
  rw [← hstep]
  simp only [Game.coe_advantage] at hreal hrandom ⊢
  rw [QuantumTest.advantage, Game.coe_advantage] at hddh'
  have hr : ddhReal F p.b = (F.conditionedSetup p.b).bind (fun pp =>
      match pp.bind (F.description p.b) with
      | some D => ddhRealAt D
      | none => PMF.pure []) := by
    unfold ddhReal
    apply congrArg (F.conditionedSetup p.b).bind
    funext pp
    cases pp.bind (F.description p.b) <;> rfl
  have hq : ddhRandom F p.b = (F.conditionedSetup p.b).bind (fun pp =>
      match pp.bind (F.description p.b) with
      | some D => ddhRandomAt D
      | none => PMF.pure []) := by
    unfold ddhRandom
    apply congrArg (F.conditionedSetup p.b).bind
    funext pp
    cases pp.bind (F.description p.b) <;> rfl
  change |(Game.succProbability ((ddhReal F p.b).bind B.run) : ℝ) -
    Game.succProbability ((ddhRandom F p.b).bind B.run)| ≤ _ at hddh'
  rw [hr, hq] at hddh'
  exact hybridHop_le hreal hrandom hddh'

theorem lem_g_secure : Statements.lem_g_secure := by
  intro F ε hDDH depths hd
  have hD := lem_g_params.2.2.2.1.eventually hDDH.2
  refine ⟨?_, ?_, levelled_view_advantage_bound F ε hDDH depths hd⟩
  · filter_upwards [hD, lem_g_params.2.2.2.2.2.2 F] with lam hsetup hF
    have hJ := (lem_g_params.1 lam).2.2.2.2
    exact ⟨by simp only [levelledHybridCount, hJ],
      fun bit => conditionedView_closeTo_initialHybrid F _ _ hsetup.1 hF bit hJ,
      finalAveragedHybrid_bit_independent _ _ _⟩
  · intro A hA hfit
    apply negligible_of_eventually_le (securityError_negligible lem_g_params hDDH.1 hd)
    filter_upwards [levelled_view_advantage_bound F ε hDDH depths hd A hA hfit] with lam h
    exact NNReal.coe_le_coe.mp (h.trans (Real.le_coe_toNNReal _))

end LevelledHE

end
