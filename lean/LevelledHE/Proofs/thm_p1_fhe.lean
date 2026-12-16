module

public import LevelledHE.Statements.thm_p1_fhe
public import LevelledHE.Proofs.lem_admissible
public import LevelledHE.Proofs.lem_cycle_game
public import LevelledHE.Proofs.lem_dec_circuit
public import LevelledHE.Proofs.lem_efficiency
public import LevelledHE.Proofs.lem_multihop
public import LevelledHE.Proofs.lem_param_asymptotics
public import LevelledHE.Proofs.lem_slot_cost
public import LevelledHE.Lib.FHE.ClosedMultiHop
public import LevelledHE.Lib.FHE.ClosedEvalLength
public import LevelledHE.Lib.FHE.ClosedEvalClock
public import LevelledHE.Lib.FHE.ClosedOrdinaryTime
import LevelledHE.Lib.ClosedMachineAlt.Time
import LevelledHE.Lib.TransitionAlt.DerivedBitTime
import LevelledHE.Lib.Efficiency.CoinMachines
import LevelledHE.Lib.Efficiency.DrawnSlotTidy
import LevelledHE.Lib.FHEEvalScheduleAlt.OrdinaryLaw
import LevelledHE.Lib.FHE.ClosedEvalBranches
public import LevelledHE.Lib.FHEAlt.ClosedIndCPA
public import LevelledHE.Lib.FHEMachineAlt.ClosedEnc
public import LevelledHE.Lib.FHEMachineAlt.ClosedDec
public import LevelledHE.Lib.FHEHopAlt.OneHop
public import LevelledHE.Lib.FHEKeyGenAlt.ClosedKeyGen
public import LevelledHE.Lib.EfficiencyAlt.P1ParamTable
public import LevelledHE.Lib.Main.FormatTime

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Lib.FHE

open Lib.ClosedMachineAlt Lib.EfficiencyAlt Lib.FHEEvalScheduleAlt

theorem thm_p1_fhe : Statements.thm_p1_fhe := by
  refine ⟨65536, ?_⟩
  intro εD εL δ hεD hεL hδ hδ₁ _ θ hθ _ _ α δ' htemplate hCycle
  obtain ⟨nandGen, identGen, hGen⟩ := lem_dec_circuit.2
  let S : LevelledSetup := ⟨α, θ, δ', nandGen, identGen⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, htests, _⟩ :=
    lem_param_asymptotics εD δ εL α θ δ' htemplate
  obtain ⟨_, _, _, _, _, hcycle⟩ :=
    lem_cycle_game S εD δ εL hεD hεL hδ hδ₁ htemplate
  have hClosed : NonuniformlyIndistinguishable (fun n => closedGameLaw S n false)
      (fun n => closedGameLaw S n true) := hcycle.mpr hCycle
  have hsecure :=
    Lib.FHEAlt.closedWrapper_indcpa lem_admissible S (closedScheme S).keyGen (closedScheme S).encrypt
      (closedKeyWords S) (fun _ => rfl) (fun _ _ => rfl)
      (fun n _ hk b => closedScheme_encrypt_on_key S n hk b) hClosed
  have hθ₀ : 0 ≤ S.theta := zero_le_one.trans hθ
  have hα₀ : 0 ≤ S.alpha := hθ₀.trans htemplate.theta_le_alpha
  have hδ₀ : 0 ≤ S.delta' := htemplate.delta'_pos.le
  have hparam := Lib.EfficiencyAlt.paramTable_polyTime S hθ₀ hα₀ hδ₀
  have htable := Lib.Efficiency.paramTable_at_lambda S hparam
  obtain ⟨transition, htransition, hlaw⟩ := efficiency_keyGen_transition S hθ₀ htable
  obtain ⟨_, hCost⟩ := lem_slot_cost α θ δ' ⟨εD, δ, εL, htemplate⟩
  have hGiven := (hCost nandGen identGen).2.2.1
  obtain ⟨_, hSlot⟩ := Lib.Efficiency.drawn_slot_tidy_of_coefficients S
    (Lib.Efficiency.isPPTOn_slotWithCoins S hθ₀ htable) hGiven
  obtain ⟨p, t, hDerived, hClock⟩ :=
    Lib.TransitionAlt.tidy_drawDerivedBits S hθ₀ htable (hCost nandGen identGen).1
  have hBits : TidyTimedOn encClosedDerivedInput (encList encNat)
      (fun a : ClosedDerivedInput => (drawDerivedBits (a.2.toPublic (S.tp a.1))).run)
      (fun _ : Unit => {a | ClosedDerivedSupported S a})
      (fun _ a => p.eval (encClosedDerivedInput a).length) :=
    ⟨t, hDerived, fun _ a ha => hClock () a ⟨ha.1, ha.2.1⟩⟩
  obtain ⟨_, hBundle⟩ := closedBundle_tidy S (closed_lane_tidy S hGen htable hBits hSlot)
  obtain ⟨q, hOrdinary⟩ := closedOrdinaryProgram_tidy S htable hBundle
  obtain ⟨run, hRun, hLaw⟩ := closedEvalBranches_clock
    lem_admissible S htable (closedOrdinaryProgram S) q hOrdinary
    (fun n d _ C cs ht hd hs => closedOrdinaryProgram_eval S n d C cs ⟨ht, hd, hs⟩)
  let E := withEvaluator (closedScheme S) run
  have hMulti : MultiHopCorrect E := multiHopCorrect_withEvaluator (closedScheme S) run hLaw
    (closedScheme_multiHop lem_admissible lem_multihop S hGen htests)
  refine ⟨E, Lib.Main.ciphertextWidth S, ?_, hMulti, hsecure,
    Lib.Main.ciphertextWidth_bound S hθ⟩
  exact {
    permits_all := fun _ _ => trivial
    correct := Lib.FHEHopAlt.correct_of_multiHopCorrect E hMulti
    compact := Lib.Main.ciphertextWidth_polyBounded S hθ
    evaluate_length_le := by
      intro n keys hkeys C cs c hc
      have heq := hLaw (n, keys.1, C, cs) ⟨keys.2, hkeys⟩
      change c ∈ (ProbComp.eval (run (n, keys.1, C, cs))).support at hc
      rw [heq] at hc
      exact (closedScheme_evaluate_length S n keys.1 C cs hc).le
    keyGen_ppt := Lib.FHEKeyGenAlt.isPPTOn_closedKeyGen S htable htransition hlaw
    encrypt_ppt := Lib.FHEMachineAlt.closedEncryptWord_ppt S htable
    evaluate_ppt := hRun
    decrypt_polyTime := Lib.FHEMachineAlt.closedDecryptWord_polyTime S htable
    secure := hsecure }

end LevelledHE

end
