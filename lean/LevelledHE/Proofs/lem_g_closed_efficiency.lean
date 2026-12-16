module

public import LevelledHE.Statements.lem_g_closed_efficiency
public import LevelledHE.Lib.GClosed.Costs
public import LevelledHE.Lib.GClosed.DecPrefix
public import LevelledHE.Lib.GClosed.Delivery
public import LevelledHE.Lib.GClosed.EvalBudget
public import LevelledHE.Lib.GClosed.EvalReplay
public import LevelledHE.Lib.GClosed.KeyWidths
public import LevelledHE.Lib.GLevelled.Width
public import LevelledHE.Lib.Efficiency.Timing
public import LevelledHE.Lib.GInfraAlt.ClosedKeyGen
public import LevelledHE.Lib.GCycleAlt.ClosedEncMachine
public import LevelledHE.Lib.GReadAlt.ClosedReplayMachine
public import LevelledHE.Lib.GSecurityAlt.ClosedEvalController
import Cslib.Foundations.Data.Polynomial.Monotone

@[expose] public section

namespace LevelledHE

open G Lib.GClosed Lib.GLevelled Lib.Efficiency Cslib Cslib.Encoding Cslib.Probability
open Lib.GReadAlt (evalLaneTrace renderClosedStages_polyTime)
open Lib.GSecurityAlt (closedControllerOn closedControllerOn_build_eq closedControllerOn_polyTime)
open Lib.GSetupAlt
open Turing.MultiTapeTM (encUnary encUnary_apply)

private abbrev encClosedKeyInput := encProd encUnary (encSubsingleton Unit)
private abbrev encClosedEncInput := encProd encUnary (encProd encBits encBool)

private theorem closed_eval_whole_machine (F : ActionFamily) : (closedScheme F).EvalEfficient :=
  closedEvalEfficient_of_controller F (closedControllerOn evalLaneTrace)
    (closedControllerOn_polyTime evalLaneTrace renderClosedStages_polyTime)
    (fun _ hKey => closedControllerOn_build_eq evalLaneTrace
      (fun lam order width C key cts hArity => renderClosedStages_eq lam order width key C cts hArity)
      F hKey)

private theorem closedClassical_from_clocks (F : ActionFamily)
    (keyP encP decP : Polynomial ℕ)
    (hKey : TimedOn encClosedKeyInput P2.encQuantumKeys (closedScheme F).keyGenOn
      (fun _ : Unit => Set.univ) (fun _ x => keyP.eval x.1))
    (hEnc : TimedOn encClosedEncInput encBits (closedScheme F).encryptOn
      (fun _ : Unit => {x | (closedScheme F).SupportedKey x.1 () P2.QuantumKeys.publicKey x.2.1})
      (fun _ x => encP.eval x.1))
    (hDec : DetTimedOn encClosedDecInput encBool (closedScheme F).decryptOn
      (fun _ : Unit => {x | (closedScheme F).SupportedKey x.1 () P2.QuantumKeys.secretKey x.2.1})
      (fun _ x => decP.eval x.1)) :
    (closedScheme F).ClassicalEfficient (encSubsingleton Unit) := by
  have hLam {α : Type} (e : α ↪ List Bool) (x : ℕ × α) :
      x.1 ≤ ((encProd encUnary e) x).length := by
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    omega
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨time, hm, hb⟩ := hKey
    exact hm.isPPTOn ⟨keyP.eval, PolynomiallyBounded.polynomial_eval keyP,
      fun x => (hb () x trivial).trans (Polynomial.eval_mono keyP (hLam _ x))⟩
  · obtain ⟨time, hm, hb⟩ := hEnc
    refine ⟨encP, time, hm, fun index x hx => ?_⟩
    have hkey : (closedScheme F).SupportedKey x.1 () P2.QuantumKeys.publicKey x.2.1 := by
      rw [hx.1, show () = index.2 from Subsingleton.elim _ _]
      exact hx.2
    exact (hb () x hkey).trans (Polynomial.eval_mono encP (hLam _ x))
  · obtain ⟨time, space, hm, hb⟩ := hDec
    refine ⟨decP, time, space, hm, fun index x hx => ?_⟩
    have hkey : (closedScheme F).SupportedKey x.1 () P2.QuantumKeys.secretKey x.2.1 := by
      rw [hx.1, show () = index.2 from Subsingleton.elim _ _]
      exact hx.2
    exact (hb () x hkey).trans (Polynomial.eval_mono decP (hLam _ x))

private theorem closed_efficiency_machine_certificates (F : ActionFamily) : ClosedEfficiency F := by
  obtain ⟨keyP, hKey⟩ := Lib.GInfraAlt.closedKeyGen_timed F
  obtain ⟨widthP, hWidth⟩ := closedKeyLaw_widths F
  obtain ⟨encP, hEnc⟩ := Lib.GCycleAlt.closedEnc_timedOn F
  obtain ⟨decP, hDec⟩ := closedDec_detTimedOn F
  have hWhole := closed_eval_whole_machine F
  obtain ⟨evalP, hEval⟩ := closedEval_sharp_of_whole hWhole
  let P := keyP + widthP + encP + decP + evalP
  refine ⟨P, timedOn_mono hKey (fun _ x => ?_), ?_,
    timedOn_mono hEnc (fun _ x => ?_), detTimedOn_mono hDec (fun _ x => ?_),
    ?_, closedClassical_from_clocks F keyP encP decP hKey hEnc hDec, hWhole⟩
  · simp only [P, Polynomial.eval_add]
    omega
  · intro lam keys hkeys
    apply (hWidth lam keys hkeys).trans
    simp only [P, Polynomial.eval_add]
    omega
  · simp only [P, Polynomial.eval_add]
    omega
  · simp only [P, Polynomial.eval_add]
    omega
  · obtain ⟨desc, qubits, control, buildT, buildS, commandT, controlT, controlS,
      hBuild, hControl, hWork⟩ := hEval
    refine ⟨desc, qubits, control, buildT, buildS, commandT, controlT, controlS, hBuild, hControl,
      fun index x hx => ?_⟩
    obtain ⟨hAction, hQ, hBound, hCommand⟩ := hWork index x hx
    refine ⟨hAction, hQ, hBound.trans ?_, hCommand⟩
    simp only [P, Polynomial.eval_add]
    omega

theorem lem_g_closed_efficiency : Statements.lem_g_closed_efficiency := by
  constructor
  · refine ⟨1, 352, by norm_num, by norm_num, ?_⟩
    simpa only [one_mul] using closed_width_bound
  · intro F
    refine ⟨closed_efficiency_machine_certificates F, ?_, ?_⟩
    · intro lam evk circuit ciphertexts
      exact closedEval_outputLength F (G.params lam) evk (P2.BooleanCircuit.decode circuit) ciphertexts
    · intro lam C keys _ ciphertexts
      exact closedEval_bounds F (G.params lam) keys.evalKey C ciphertexts

end LevelledHE
end
