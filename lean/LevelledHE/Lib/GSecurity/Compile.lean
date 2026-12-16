module

public import LevelledHE.Lib.GSecurity.ReplaySimulationLaw
public import LevelledHE.Lib.GSecurity.AdvisedRun
public import LevelledHE.Lib.GSecurity.Transfer
public import LevelledHE.Lib.GSetupAlt.ReplayConfigBounds
public import LevelledHE.Proofs.lem_g_params
import Cslib.Foundations.Data.Polynomial.Monotone

@[expose] public section

namespace LevelledHE.Lib.GSecurity

open Cslib Cslib.Probability Filter LevelledHE.G
open LevelledHE.Lib.GCycle
open LevelledHE.Lib.GInfraAlt (exists_samplerCircuitFamily)
open LevelledHE.Lib.GSetup
open LevelledHE.Lib.GSetupAlt
open LevelledHE.P2 (QuantumTest)
open Turing.MultiTapeTM (length_delimit)

private theorem replayOutputWidth_le (F : ActionFamily) (p : Params) (L : ℕ)
    (step : LevelledHybridStep L p.dictionaryList.length) (bit : Bool)
    (clock fuel width : ℕ) (hSetup : F.SetupSucceeds p.b)
    (hfit : ∀ D : GroupAction p.b, F.ValidDescription D →
      QuantumTest.Fits width (levelledHybridLaw p L D step.index bit)) :
    (replayConfigAt F p L clock fuel step bit).outputWidth ≤ width := by
  obtain ⟨pp, hpp⟩ := hSetup
  obtain ⟨D, hD⟩ := (F.descriptionSupport p.b pp).1 hpp
  have hpp' := F.descriptionWord p.b pp D hD
  have hD' : F.ValidDescription D := by
    unfold ActionFamily.ValidDescription
    rwa [hpp']
  obtain ⟨w, hw⟩ := (levelledHybridLaw p L D step.index bit).support_nonempty
  have hm := hfit D hD' w hw
  rw [length_delimit, levelledHybridLaw_support_width p L D step.index bit hw, hpp',
    F.descriptionWidth p.b pp hpp, F.pointWidth p.b pp D hD] at hm
  exact hm

/-- The quantum reduction adds a Boolean sampler before the one execution of the adversary.
Its overhead has a polynomial bound uniform over hybrid position, bit, and adversary. -/
theorem compile_levelledDDHSimulation (F : ActionFamily) (depths : ℕ → ℕ)
    (hd : PolynomiallyBounded depths) :
    ∃ overhead : Polynomial ℕ, ∀ᶠ lam : ℕ in atTop,
      let p := G.params lam
      let L := depths lam
      ∀ (bit : Bool) (step : LevelledHybridStep L p.dictionaryList.length) (A : QuantumTest),
        (∀ D : GroupAction p.b, F.ValidDescription D →
          QuantumTest.Fits A.inputQubits (levelledHybridLaw p L D step.index bit) ∧
            QuantumTest.Fits A.inputQubits (levelledHybridLaw p L D (step.index + 1) bit)) →
        ∃ B : QuantumTest,
          B.inputQubits = ddhInputWidth F p.b ∧
          B.size ≤ A.size + overhead.eval lam ∧ B.RunsOnce A ∧
          ∀ input : List Bool, input.length = B.inputQubits →
            F.ValidWord p.b (input.take (F.descriptionBits p.b)) →
            B.run input = (levelledDDHSimulation F p L step bit input).bind
              (fun word => A.run (QuantumTest.padInput A.inputQubits word)) := by
  obtain ⟨PI, inspect, hinspect, hinspect_spec⟩ := actionFamily_inspect_typed_replay F
  obtain ⟨PA, act, hact, hact_spec⟩ := actionFamily_cappedAct_replay F
  obtain ⟨coins, circuits, pc, ps, _, hcoins, hsize, hrun⟩ := exists_samplerCircuitFamily
    (replayDDH_isPPTOn hinspect hact) ReplayConfig.inputWidth_polytime ReplayConfig.outputWidth_polytime
  obtain ⟨pcfg, hcfg⟩ := replayConfigAt_length_le_polynomial F depths hd PI PA
  obtain ⟨poutput, houtput⟩ := replayConfigAt_outputWidth_le_polynomial F depths hd PI PA
  obtain ⟨pinput, hinput⟩ := (ddhInputWidth_polynomiallyBounded F).exists_polynomial_le
  let overhead : Polynomial ℕ := pinput + (pc.comp pcfg + ps.comp pcfg + 1) +
    (2 * pc.comp pcfg + 34 * (3 * ps.comp pcfg + poutput))
  refine ⟨overhead, ?_⟩
  have hsetup := lem_g_params.2.2.2.1.eventually (setupSucceeds_eventually F)
  filter_upwards [hcfg, hsetup] with lam hcfg hsetup
  dsimp only
  intro bit step A hfit
  let p := G.params lam
  let L := depths lam
  let cfg := replayConfigAt F p L (PI.eval p.b) (PA.eval p.b) step bit
  have hout := replayOutputWidth_le F p L step bit (PI.eval p.b) (PA.eval p.b) A.inputQubits
    hsetup (fun D hD => (hfit D hD).1)
  let B := advisedSampler A (circuits cfg) hout
  have hBwidth : B.inputQubits = ddhInputWidth F p.b := advisedSampler_inputQubits A _ hout
  refine ⟨B, hBwidth, ?_, advisedSampler_runsOnce A _ hout, ?_⟩
  · have hs := advisedSampler_size A (circuits cfg) hout
    have hlen : (encReplayConfig cfg).length ≤ pcfg.eval lam := hcfg step bit
    have hcc := (hcoins cfg).trans (Polynomial.eval_mono pc hlen)
    have hcs := (hsize cfg).trans (Polynomial.eval_mono ps hlen)
    have hco : cfg.outputWidth ≤ poutput.eval lam := houtput lam step bit
    have hci : cfg.inputWidth ≤ pinput.eval lam := (hinput lam).2
    apply hs.trans (Nat.add_le_add_left ?_ A.size)
    simp only [overhead, samplerScratch, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_one, Polynomial.eval_ofNat]
    exact Nat.add_le_add (Nat.add_le_add hci (Nat.add_le_add_right (Nat.add_le_add hcc hcs) 1))
      (Nat.add_le_add (Nat.mul_le_mul_left 2 hcc)
        (Nat.mul_le_mul_left 34 (Nat.add_le_add (Nat.mul_le_mul_left 3 hcs) hco)))
  · intro input hi hValid
    rw [hBwidth] at hi
    obtain ⟨heq, hwidth⟩ := replayDDH_eq_simulation F p L step bit (PI.eval p.b) (PA.eval p.b)
      (fun pp hpp => hinspect_spec p.b pp hpp _ (by simp))
      (fun pp actor point fallback hpp ha hw => hact_spec p.b pp actor point fallback hpp ha hw _ le_rfl)
      input hi hValid
    exact advisedSampler_run_of_law A (circuits cfg) hout input hi
      (levelledDDHSimulation F p L step bit input) ((hrun cfg input hi hwidth).symm.trans heq)

end LevelledHE.Lib.GSecurity

end
