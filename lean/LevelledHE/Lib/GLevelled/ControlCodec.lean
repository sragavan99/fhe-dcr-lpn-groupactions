module

public import LevelledHE.Lib.GSecurityAlt.LevelledControlPlan
public import LevelledHE.Defs.P2.SchemeEfficiency
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open Cslib Turing.MultiTapeTM
open Lib.GSecurityAlt

private def controlNodeDecoder : Decoder encLevelledControlNode :=
  (Decoder.bits.sum (Decoder.bits.list.pair
    (Decoder.unary.sum (Decoder.unary.pair Decoder.unary)))).option

private def controlFieldsDecoder : Decoder encLevelledControlFields :=
  Decoder.unary.pair (Decoder.unary.pair (Decoder.unary.pair (Decoder.unary.pair (Decoder.nat.pair
    (Decoder.unary.pair (Decoder.unary.pair (Decoder.unary.pair (Decoder.unary.pair
      (Decoder.unary.pair controlNodeDecoder.list)))))))))

private def controlDataDecoder : Decoder encLevelledControlData :=
  controlFieldsDecoder.map LevelledControlData.ofFields LevelledControlData.fields
    (fun _ => rfl) (fun x => by
      obtain ⟨b, width, J, v, order, count, selection, slotWidth, deliveries, outputIndex, nodes⟩ := x
      rfl)

/-- Strict decoding for the evaluator's internal plan word. -/
@[no_expose] def levelledControlPlanDecoder : PartialDecoder encLevelledControlPlan :=
  .ofDecoder (Decoder.bits.sum controlDataDecoder)

/-- Read the plan field from a machine query and evaluate its typed indexed controller. -/
def levelledControllerOn
    (command : LevelledControlPlan → ℕ → List Bool → Option (List Bool))
    (x : P2.QuantumControllerInput) : Option (List Bool) :=
  (levelledControlPlanDecoder.decode x.1).elim none (fun plan => command plan x.2.1 x.2.2)

theorem levelledControllerOn_encode
    (command : LevelledControlPlan → ℕ → List Bool → Option (List Bool))
    (plan : LevelledControlPlan) (step : ℕ) (history : List Bool) :
    levelledControllerOn command (encLevelledControlPlan plan, step, history) =
      command plan step history := by
  simp only [levelledControllerOn, PartialDecoder.decode_enc, Option.elim_some]

private theorem optionCommand_fullTag :
    ComputableInPolyTime id (encSilentOption encBits) (Cslib.Encoding.encOption encBits) := by
  have hword : ComputableInPolyTime (fun x => encSilentOption encBits x)
      (encSilentOption encBits) encBits := .of_eq fun _ => rfl
  have htag := ComputableInPolyTime.ite ComputableInPolyTime.bitsIsEmpty
    (ComputableInPolyTime.const [false]) ComputableInPolyTime.id'
  exact (htag.comp hword).of_enc_eq fun x => by cases x <;> rfl

theorem levelledControllerOn_polyTime
    {command : LevelledControlPlan → ℕ → List Bool → Option (List Bool)}
    (h : ComputableInPolyTime (fun x : LevelledControlPlan × ℕ × List Bool => command x.1 x.2.1 x.2.2)
      (encProd encLevelledControlPlan (encProd encNat encBits)) (encOption encBits)) :
    ComputableInPolyTime (levelledControllerOn command) P2.encQuantumControllerInput
      (Cslib.Encoding.encOption encBits) := by
  let rest := encProd encNat encBits
  let input := encProd encBits rest
  let middle := encProd input encLevelledControlPlan
  let run (x : P2.QuantumControllerInput) (plan : LevelledControlPlan) := command plan x.2.1 x.2.2
  have hdecode := levelledControlPlanDecoder.computable.comp (ComputableInPolyTime.fst encBits rest)
  have hquery : ComputableInPolyTime
      (fun x : P2.QuantumControllerInput × LevelledControlPlan => (x.2, x.1.2))
      middle (encProd encLevelledControlPlan rest) :=
    (ComputableInPolyTime.snd input encLevelledControlPlan).prod
      ((ComputableInPolyTime.fst input encLevelledControlPlan).snd')
  exact optionCommand_fullTag.comp
    (hdecode.optionElimWithInput (body := run) (ComputableInPolyTime.const none) (h.comp hquery))

end LevelledHE.Lib.GLevelled

end
