module

public import LevelledHE.Statements.lem_g_cycle_game
public import LevelledHE.Proofs.lem_g_params
public import LevelledHE.Lib.GCycle.Statistical
public import LevelledHE.Lib.GCycle.InverseCircuit

@[expose] public section

namespace LevelledHE

open G Cslib Cslib.Crypto Cslib.Probability Cslib.Encoding Filter
open P2 (QuantumTest)
open Lib.GCycle
open scoped NNReal ENNReal

private noncomputable def cyclePaddedAdv (A : QuantumTest) (law : Bool → PMF (List Bool)) : ℝ≥0 :=
  let pad := QuantumTest.padInput A.inputQubits
  A.advantage ((law true).map pad) ((law false).map pad)

private noncomputable def cycleIdealView (F : ActionFamily) (p : Params) (bit : Bool) :=
  (closedCycleGame F p bit).bind (closedCyclePublish F p)

private theorem cyclePaddedAdv_comm (A : QuantumTest) (law : Bool → PMF (List Bool)) :
    A.advantage ((law false).map (QuantumTest.padInput A.inputQubits))
      ((law true).map (QuantumTest.padInput A.inputQubits)) =
      cyclePaddedAdv A law :=
  Game.advantage_comm _ _

private theorem cycleParameters (F : ActionFamily) :
    ∀ᶠ lam : ℕ in atTop,
      let p := G.params lam
      F.SetupSucceeds p.b ∧ (F.setupFailure p.b).toReal ≤ 1 / 2 ∧
      ∀ bit, CloseTo (closedConditionedINDCPA F p bit) (cycleIdealView F p bit)
        (closedCycleSamplingError p) := by
  have htwo := lem_g_params.2.2.2.2.1 1 (by norm_num) (Polynomial.C 2)
    (by intro lam; norm_num)
  filter_upwards [lem_g_params.2.2.2.2.2.2 F, htwo] with lam hF htwo
  let p := G.params lam
  have hb : 1 ≤ p.b := (by decide : 1 ≤ 8).trans
    ((Nat.le_add_left 8 (p.v ^ 4)).trans (lem_g_params.1 lam).1)
  have hs := Lib.GSetup.setupSucceeds_of_setupBound F hb hF.1
  have hf : (F.setupFailure p.b).toReal ≤ 1 / 2 := by
    calc
      _ ≤ setupError p.b := hF.1
      _ ≤ 1 / 2 := by simpa only [Polynomial.eval_C] using htwo.2.2.1
  refine ⟨hs, hf, fun bit => ?_⟩
  exact closedConditioned_closeTo_ideal F p hs hF.2.2 (lem_g_params.1 lam).2.2.2.2 bit

private theorem cyclePaddedAdv_ideal_forward (F : ActionFamily) (p : Params)
    (A B : QuantumTest) (hs : F.SetupSucceeds p.b)
    (hrun : ∀ word, word.length = closedCycleWidth F p →
      B.run word = (closedCyclePublish F p word).bind
        (fun view => A.run (QuantumTest.padInput A.inputQubits view))) :
    cyclePaddedAdv A (cycleIdealView F p) = closedCycleAdvantage F p B := by
  classical
  have heq (bit : Bool) : ((cycleIdealView F p bit).map (QuantumTest.padInput A.inputQubits)).bind A.run =
      (closedCycleGame F p bit).bind B.run := by
    rw [cycleIdealView, PMF.bind_map, PMF.bind_bind]
    apply Probability.PMF.bind_congr_on_support
    intro word hw
    exact (hrun word (closedCycle_support_width F p hs bit hw)).symm
  simp only [cyclePaddedAdv, closedCycleAdvantage, ite_eq_left hs, QuantumTest.advantage, heq]

private theorem cyclePaddedAdv_ideal_backward (F : ActionFamily) (p : Params)
    (A B : QuantumTest) (hs : F.SetupSucceeds p.b)
    (hrun : ∀ view,
      (view = quantumINDCPAWord [] [] [] ∨ ∃ word tape, word.length = closedCycleWidth F p ∧
        tape.length = F.tapeBits p.b ∧ view = cyclePublishAtTape F p tape word) →
      B.run (QuantumTest.padInput B.inputQubits view) =
        A.run (closedCycleFromINDCPA F p view)) :
    cyclePaddedAdv B (cycleIdealView F p) = closedCycleAdvantage F p A := by
  classical
  have heq (bit : Bool) : ((cycleIdealView F p bit).map (QuantumTest.padInput B.inputQubits)).bind B.run =
      (closedCycleGame F p bit).bind A.run := by
    rw [cycleIdealView, PMF.bind_map, PMF.bind_bind]
    apply Probability.PMF.bind_congr_on_support
    intro word hword
    have hw := closedCycle_support_width F p hs bit hword
    conv_rhs => rw [← PMF.bind_const (closedCyclePublish F p word) (A.run word)]
    apply Probability.PMF.bind_congr_on_support
    intro view hv
    have hshape : ∃ tape, tape.length = F.tapeBits p.b ∧ view = cyclePublishAtTape F p tape word := by
      rw [closedCyclePublish_eq, PMF.mem_support_map_iff, BitString.eval_sampleList] at hv
      obtain ⟨tape, ht, hview⟩ := hv
      exact ⟨tape, BitString.mem_support_uniformList_iff.mp ht, hview.symm⟩
    obtain ⟨tape, ht, hview⟩ := hshape
    exact (hrun view (Or.inr ⟨word, tape, hw, ht, hview⟩)).trans
      (congrArg A.run (closedCycle_unpublish F p word hw view hv))
  simp only [cyclePaddedAdv, closedCycleAdvantage, ite_eq_left hs, QuantumTest.advantage, heq]

private theorem cycleScheme_fits (F : ActionFamily) (lam : ℕ) (bit : Bool) :
    QuantumTest.Fits (2 * cycleINDCPAWidth F (G.params lam) + 1)
      ((closedScheme F).indCPALaw lam () bit) := by
  intro view hv
  rw [length_delimit]
  have h := closedIndCPA_width_le F lam bit hv
  omega

private theorem closedCycleAssumption_iff_indCPA (F : ActionFamily) :
    (closedScheme F).INDCPA (fun _ => ()) ↔ KeyCycleAssumption F := by
  have herror := closedCycleSamplingError_negligible lem_g_params
  constructor
  · intro hsecure A hA _
    obtain ⟨B, hB, hwidth, hrun⟩ := cycleUnpublish_advised lem_g_params F A hA
    have hfits : ∀ᶠ lam : ℕ in atTop,
        QuantumTest.Fits (B lam).inputQubits ((closedScheme F).indCPALaw lam () false) ∧
        QuantumTest.Fits (B lam).inputQubits ((closedScheme F).indCPALaw lam () true) :=
      Eventually.of_forall fun lam => hwidth lam ▸ ⟨cycleScheme_fits F lam false, cycleScheme_fits F lam true⟩
    have hreal := (hsecure B hB hfits).congr' (Eventually.of_forall fun lam =>
      cyclePaddedAdv_comm (B lam) ((closedScheme F).indCPALaw lam ()))
    apply negligible_of_eventually_le ((hreal.const_mul 2).add (herror.const_mul 2))
    filter_upwards [cycleParameters F] with lam hp
    let p := G.params lam
    have hfactor := closedIndCPA_advantage_factor F lam hp.1 (B lam)
    have hnear := conditioned_advantage_near_ideal (B lam) (closedConditionedINDCPA F p)
      (cycleIdealView F p) (closedCycleSamplingError p) hp.2.2
    change |(cyclePaddedAdv (B lam) (closedConditionedINDCPA F p) : ℝ) -
      cyclePaddedAdv (B lam) (cycleIdealView F p)| ≤ 2 * (closedCycleSamplingError p : ℝ) at hnear
    rw [cyclePaddedAdv_ideal_backward F p (A lam) (B lam) hp.1 (hrun lam).2] at hnear
    have hcoef : (1 / 2 : ℝ) ≤ 1 - (F.setupFailure p.b).toReal := by linarith only [hp.2.1]
    have hmul := mul_le_mul_of_nonneg_right hcoef
      (NNReal.coe_nonneg (cyclePaddedAdv (B lam) (closedConditionedINDCPA F p)))
    change (cyclePaddedAdv (B lam) ((closedScheme F).indCPALaw lam ()) : ℝ) =
      (1 - (F.setupFailure p.b).toReal) * cyclePaddedAdv (B lam) (closedConditionedINDCPA F p) at hfactor
    apply NNReal.coe_le_coe.mp
    simp only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    linarith only [hmul, hfactor, (abs_le.mp hnear).1]
  · intro hcycle A hA _
    obtain ⟨B, hB, hwidth, hrun⟩ := cyclePublish_advised lem_g_params F A hA
    have hexact := hcycle B hB (fun lam _ => hwidth lam)
    apply negligible_of_eventually_le (hexact.add (herror.const_mul 2))
    filter_upwards [cycleParameters F] with lam hp
    let p := G.params lam
    change (A lam).advantage
      (((closedScheme F).indCPALaw lam () false).map (QuantumTest.padInput (A lam).inputQubits))
      (((closedScheme F).indCPALaw lam () true).map (QuantumTest.padInput (A lam).inputQubits)) ≤ _
    rw [cyclePaddedAdv_comm]
    have hfactor := closedIndCPA_advantage_factor F lam hp.1 (A lam)
    have hnear := conditioned_advantage_near_ideal (A lam) (closedConditionedINDCPA F p)
      (cycleIdealView F p) (closedCycleSamplingError p) hp.2.2
    change |(cyclePaddedAdv (A lam) (closedConditionedINDCPA F p) : ℝ) -
      cyclePaddedAdv (A lam) (cycleIdealView F p)| ≤ 2 * (closedCycleSamplingError p : ℝ) at hnear
    rw [cyclePaddedAdv_ideal_forward F p (A lam) (B lam) hp.1 (hrun lam).2] at hnear
    have hcoef : 1 - (F.setupFailure p.b).toReal ≤ 1 :=
      sub_le_self _ ENNReal.toReal_nonneg
    have hmul := mul_le_mul_of_nonneg_right hcoef
      (NNReal.coe_nonneg (cyclePaddedAdv (A lam) (closedConditionedINDCPA F p)))
    change (cyclePaddedAdv (A lam) ((closedScheme F).indCPALaw lam ()) : ℝ) =
      (1 - (F.setupFailure p.b).toReal) * cyclePaddedAdv (A lam) (closedConditionedINDCPA F p) at hfactor
    apply NNReal.coe_le_coe.mp
    simp only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    linarith only [hmul, hfactor, (abs_le.mp hnear).2]

theorem lem_g_cycle_game : Statements.lem_g_cycle_game := by
  intro F
  refine ⟨?_, closedCycleSamplingError_negligible lem_g_params, ?_, ?_,
    closedCycleAssumption_iff_indCPA F⟩
  · filter_upwards [cycleParameters F] with lam hp
    let p := G.params lam
    refine ⟨hp.1, hp.2.1, ?_, fun A => ?_⟩
    · intro bit
      refine ⟨hp.2.2 bit, fun word hw => ?_⟩
      have hwidth := closedCycle_support_width F p hp.1 bit hw
      exact ⟨hwidth, fun view hv => closedCycle_unpublish F p word hwidth view hv⟩
    · have hnear := conditioned_advantage_near_ideal A (closedConditionedINDCPA F p)
        (cycleIdealView F p) (closedCycleSamplingError p) hp.2.2
      exact ⟨cyclePaddedAdv A (closedConditionedINDCPA F p), rfl,
        closedIndCPA_advantage_factor F lam hp.1 A, hnear⟩
  · intro A hA
    obtain ⟨B, hB, hwidth, hrun⟩ := cyclePublish_advised lem_g_params F A hA
    exact ⟨B, hB, fun lam _ => hwidth lam, Eventually.of_forall hrun⟩
  · intro A hA
    obtain ⟨B, hB, hwidth, hrun⟩ := cycleUnpublish_advised lem_g_params F A hA
    refine ⟨B, hB, Eventually.of_forall fun lam => ⟨(hrun lam).1, fun bit => ?_⟩⟩
    refine ⟨?_, fun word hw => (hrun lam).2 word (closedIndCPA_hasShape F lam bit hw)⟩
    rw [hwidth lam]
    exact cycleScheme_fits F lam bit

end LevelledHE

end
