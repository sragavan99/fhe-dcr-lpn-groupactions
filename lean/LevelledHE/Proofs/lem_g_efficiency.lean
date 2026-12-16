module

public import LevelledHE.Statements.lem_g_efficiency
public import LevelledHE.Lib.GLevelled.Width
public import LevelledHE.Lib.GLevelled.KeyWidths
public import LevelledHE.Lib.GLevelled.EncMachine
public import LevelledHE.Lib.GLevelled.ControlCodec
public import LevelledHE.Lib.GLevelled.EvalCommand
public import LevelledHE.Lib.GLevelled.EvalBudget
public import LevelledHE.Lib.GLevelled.OperationBudget
public import LevelledHE.Lib.GLevelled.MachineBudget
public import LevelledHE.Lib.GLevelled.WordLength
public import LevelledHE.Lib.GSetupAlt.ParameterMachine
public import LevelledHE.Lib.GSetupAlt.DecMachine
public import LevelledHE.Lib.GSecurityAlt.KeyGenMachine
public import LevelledHE.Lib.GSecurityAlt.LevelledLaneAdapter
public import LevelledHE.Lib.Efficiency.Timing
import Cslib.Foundations.Data.Polynomial.Monotone

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Encoding Cslib.Probability G
open Turing.MultiTapeTM (encUnary encUnary_apply ComputableInPolyTime)
open Lib.GLevelled Lib.GSecurityAlt Lib.GSetupAlt Lib.Efficiency Lib.GInfraAlt

/-- The Eval paragraph of `lem:g-efficiency` in `g_levelled.tex` gives a polynomial
builder and indexed controller that recover the exact qubit count and command. -/
private theorem levelled_eval_machines (F : ActionFamily) :
    let E := levelledScheme F
    ∃ (prepare : QuantumEvalInput → ℕ × LevelledControlPlan)
      (command : LevelledControlPlan → ℕ → List Bool → Option (List Bool)),
      ComputableInPolyTime prepare encQuantumEvalInput (encProd encUnary encLevelledControlPlan) ∧
      ComputableInPolyTime (fun x : LevelledControlPlan × ℕ × List Bool => command x.1 x.2.1 x.2.2)
        (encProd encLevelledControlPlan (encProd encNat encBits))
        (Turing.MultiTapeTM.encSilentOption encBits) ∧
      (∀ depth x, E.SupportedKey x.lam depth P2.QuantumKeys.evalKey x.evalKey →
        (prepare x).1 = (E.evaluateOn x).procedure.qubits) ∧
      ∀ depth x, E.SupportedKey x.lam depth P2.QuantumKeys.evalKey x.evalKey →
        let proc := (E.evaluateOn x).procedure
        ∀ step history, step ≤ proc.program.maxOperations false → history.length ≤ step →
          command (prepare x).2 step history = proc.program.command id step history := by
  let command := levelledControlCommand levelledLaneRenderer
  refine ⟨buildLevelledEvalPlan, command, buildLevelledEvalPlan_polyTime,
    levelledControlCommand_polyTime levelledLaneRenderer levelledLaneRenderer_timed, ?_, ?_⟩
  · intro depth x hx
    exact congrArg Prod.fst (buildLevelledEvalPlan_agreement F x depth hx)
  · intro depth x hx
    dsimp only
    intro step history _ _
    have hplan := congrArg Prod.snd (buildLevelledEvalPlan_agreement F x depth hx)
    change command (buildLevelledEvalPlan x).2 step history = _
    rw [hplan]
    exact typedLevelledPlan_command
      (levelledControlCommand_eq levelledLaneRenderer levelledLaneRenderer_correct)
      (levelledControlCommand_fallback levelledLaneRenderer) F x step history

private theorem levelled_eval_whole_machine (F : ActionFamily) : (levelledScheme F).EvalEfficient := by
  obtain ⟨prepare, command, hBuilder, hController, hQubits, hCommand⟩ := levelled_eval_machines F
  obtain ⟨P, hOps⟩ := levelledEval_operations_polynomial F
  let description (x : QuantumEvalInput) := encLevelledControlPlan (prepare x).2
  have hRawBuilder : ComputableInPolyTime (fun x => ((prepare x).1, description x))
      encQuantumEvalInput (encProd encUnary encBits) := hBuilder.of_enc_eq fun _ => rfl
  exact evalEfficient_of_polyTime (levelledScheme F) (fun x => (prepare x).1) description
    (levelledControllerOn command) hRawBuilder (levelledControllerOn_polyTime hController)
    ⟨P, fun _ x _ => hOps x⟩ hQubits
    (fun depth x hx step history hs hh =>
      (levelledControllerOn_encode command (prepare x).2 step history).trans
        (hCommand depth x hx step history hs hh))

private theorem levelledEfficiency_of_machines (F : ActionFamily) : LevelledEfficiency F := by
  obtain ⟨paramP, hParam⟩ := detTimedOn_levelledParameterWord
  obtain ⟨keyP, hKey⟩ := Lib.GSecurityAlt.levelledKeyGen_timed F
  obtain ⟨widthP, hWidth⟩ := levelledKeyLaw_widths F
  obtain ⟨encP, hEnc⟩ := levelledEnc_sharp_timedOn F
  obtain ⟨decP, hDec⟩ := levelledDec_detTimedOn F
  have hWhole := levelled_eval_whole_machine F
  obtain ⟨evalP, hEval⟩ := levelledEval_sharp_of_whole hWhole
  let P := paramP + keyP + widthP + encP + decP + evalP
  refine ⟨P, detTimedOn_mono hParam (fun _ x => ?_), timedOn_mono hKey (fun _ x => ?_),
    ?_, timedOn_mono hEnc (fun _ x => ?_), detTimedOn_mono hDec (fun _ x => ?_),
    ?_, ?_, hWhole⟩
  · simp only [P, Polynomial.eval_add]
    omega
  · simp only [P, Polynomial.eval_add]
    omega
  · intro lam L keys hkeys
    obtain ⟨hPk, hEvk, hSk⟩ := hWidth lam L keys hkeys
    have hle : widthP.eval lam ≤ P.eval lam := by
      simp only [P, Polynomial.eval_add]
      omega
    exact ⟨hPk.trans hle, hEvk.trans (Nat.mul_le_mul_left _ hle), hSk⟩
  · simp only [P, Polynomial.eval_add]
    omega
  · simp only [P, Polynomial.eval_add]
    omega
  · obtain ⟨desc, qubits, control, buildT, buildS, commandT, controlT, controlS, hBuild, hControl, hWork⟩ := hEval
    refine ⟨desc, qubits, control, buildT, buildS, commandT, controlT, controlS, hBuild, hControl,
      fun index x hx => ?_⟩
    obtain ⟨hAction, hQ, hBound, hCommand⟩ := hWork index x hx
    refine ⟨hAction, hQ, hBound.trans ?_, hCommand⟩
    simp only [P, Polynomial.eval_add]
    omega
  · refine ⟨Lib.GSecurityAlt.levelledKeyGen_isPPTOn F, ?_, levelledDec_wholeInput_detTimedOn F⟩
    obtain ⟨time, hm, hb⟩ := hEnc
    refine ⟨encP, time, hm, fun index x hx => ?_⟩
    have hkey : (levelledScheme F).SupportedKey x.1 index.2 P2.QuantumKeys.publicKey x.2.1 := by
      rw [hx.1]
      exact hx.2
    apply (hb index.2 x hkey).trans (Polynomial.eval_mono encP ?_)
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    omega

theorem lem_g_efficiency : Statements.lem_g_efficiency := by
  exact ⟨352, by norm_num, levelled_width_bound, fun F =>
    ⟨levelledEfficiency_of_machines F, levelledOperationBound_proved F, levelledOutputFormat_proved F⟩⟩

end LevelledHE
end
