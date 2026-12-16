module

public import LevelledHE.Lib.DecCircuit.Gadget
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-! Polynomial-time certificates for the two lane generators on their frozen encodings. -/

@[expose] public section

namespace LevelledHE.Lib.DecCircuit

open Cslib Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

private theorem lane_width_polytime :
    ComputableInPolyTime (fun p : LaneInput => p.1) encLaneCircuitInput encUnary :=
  fst encUnary (encProd encNat (encList (encList encNat)))

private theorem lane_arity_unary_polytime :
    ComputableInPolyTime (fun p : LaneInput => 4 * p.1 + 2) encLaneCircuitInput encUnary :=
  unary_add' (unary_mul' (const 4) lane_width_polytime) (const 2)

private theorem lane_arity_binary_polytime :
    ComputableInPolyTime (fun p : LaneInput => 4 * p.1 + 2) encLaneCircuitInput encNat :=
  unary_to_binary.comp lane_arity_unary_polytime

private theorem paramΓ_polytime :
    ComputableInPolyTime (fun p : LaneInput => paramΓ p.1) encLaneCircuitInput encUnary := by
  have harg := unary_mul' (const 64) (unary_add' lane_width_polytime (const 1))
  have hlog := (unary_clog_const 2).comp harg
  exact unary_add' (unary_mul' (const 9) ((unary_pow 3).comp hlog)) (const 1)

private theorem decoder_code_polytime {decoder : Decoder}
    (h : ComputableInPolyTime
      (fun p => (⟨4 * p.1 + 2, decoder p⟩ : Σ n, Circuit nandSignature n 1))
      encDecoderInput encNandCircuit) :
    ComputableInPolyTime (fun p => (decoder p).code) encDecoderInput
      (Circuit.encCode encNandOp) := by
  have hpair : ComputableInPolyTime (fun s : Σ n, Circuit nandSignature n 1 => (s.1, s.2.code))
      encNandCircuit (encProd encUnary (Circuit.encCode encNandOp)) :=
    of_eq fun _ => rfl
  exact (snd encUnary (Circuit.encCode encNandOp)).comp (hpair.comp h)

private theorem decoder_at_polytime {decoder : Decoder}
    (h : ComputableInPolyTime (fun p => (decoder p).code) encDecoderInput
      (Circuit.encCode encNandOp)) (offset : ℕ) :
    ComputableInPolyTime (fun q : Σ _ : LaneInput, Fin 33 =>
      (decoderAt decoder q.1 offset q.2).code)
      (Circuit.encWithFinUnary encLaneCircuitInput (fun _ => 33))
      (Circuit.encCode encNandOp) := by
  have hself := id' (encIn := Circuit.encWithFinUnary encLaneCircuitInput (fun _ => 33))
  have hp := Circuit.computableInPolyTime_withFinUnary_fst hself
  have hi := Circuit.computableInPolyTime_withFinUnary_val hself
  have hrest := (snd encUnary (encProd encNat (encList (encList encNat)))).comp hp
  have hN := (fst encNat (encList (encList encNat))).comp hrest
  have hcs := (snd encNat (encList (encList encNat))).comp hrest
  have hrow := listGetDWithInput hcs (unary_add' (const offset) hi) []
  exact h.comp ((lane_width_polytime.comp hp).prod (hN.prod hrow))

private theorem lane_constants_polytime :
    ComputableInPolyTime (fun p : LaneInput => (laneConstants (4 * p.1)).code)
      encLaneCircuitInput (Circuit.encCode encNandOp) := by
  unfold laneConstants
  apply Circuit.computableInPolyTime_code_wiring (hm := const 2)
  have hself := id' (encIn := Circuit.encWithFinUnary encLaneCircuitInput (fun _ => 2))
  have hp := Circuit.computableInPolyTime_withFinUnary_fst hself
  have hi := Circuit.computableInPolyTime_withFinUnary_val hself
  exact unary_to_binary.comp (unary_add' (unary_mul' (const 4) (lane_width_polytime.comp hp)) hi)

private theorem majority_lane_polytime (C : NandCircuit 33 1) {decoder : Decoder}
    (hD : ComputableInPolyTime (fun p => (decoder p).code) encDecoderInput
      (Circuit.encCode encNandOp)) (offset : ℕ) :
    ComputableInPolyTime (fun p => (majorityLane C decoder p offset).code)
      encLaneCircuitInput (Circuit.encCode encNandOp) := by
  unfold majorityLane
  apply Circuit.computableInPolyTime_code_comp lane_arity_binary_polytime (const C.code)
  apply Circuit.computableInPolyTime_code_append lane_arity_binary_polytime
    _ lane_constants_polytime
  exact Circuit.computableInPolyTime_code_pi lane_arity_binary_polytime
    (const 33) (decoder_at_polytime hD offset)

private theorem nand_lane_polytime (C : NandCircuit 33 1) {decoder : Decoder}
    (hD : ComputableInPolyTime (fun p => (decoder p).code) encDecoderInput
      (Circuit.encCode encNandOp)) :
    ComputableInPolyTime (fun p => (nandLane C decoder p).code)
      encLaneCircuitInput (Circuit.encCode encNandOp) := by
  unfold nandLane
  apply Circuit.computableInPolyTime_code_comp lane_arity_binary_polytime
    (const (Circuit.oneGate (σ := nandSignature) .nand (id : Fin 2 → Fin 2)).code)
  exact Circuit.computableInPolyTime_code_append lane_arity_binary_polytime
    (majority_lane_polytime C hD 0) (majority_lane_polytime C hD 33)

private theorem level_lane_polytime {levelize : Levelizer}
    (hL : ComputableInPolyTime levelize (encProd encUnary encNandCircuit) encLeveledCircuit)
    {C : (p : LaneInput) → NandCircuit (4 * p.1) 1}
    (hC : ComputableInPolyTime (fun p => (C p).code) encLaneCircuitInput
      (Circuit.encCode encNandOp)) :
    ComputableInPolyTime (levelLane levelize C) encLaneCircuitInput encLeveledCircuit := by
  have htyped : ComputableInPolyTime
      (fun p => (⟨4 * p.1 + 2, C p⟩ : Σ n, Circuit nandSignature n 1))
      encLaneCircuitInput encNandCircuit :=
    (lane_arity_unary_polytime.prod hC).of_enc_eq fun _ => rfl
  exact hL.comp (paramΓ_polytime.prod htyped)

/-- On the frozen encodings, the two generators are compositions of polynomial-time
decoder construction, fixed majority circuits, circuit composition and levelling. -/
theorem lane_generators_polytime {decoder : Decoder} {levelize : Levelizer}
    (C : NandCircuit 33 1)
    (hD : ComputableInPolyTime
      (fun p => (⟨4 * p.1 + 2, decoder p⟩ : Σ n, Circuit nandSignature n 1))
      encDecoderInput encNandCircuit)
    (hL : ComputableInPolyTime levelize (encProd encUnary encNandCircuit) encLeveledCircuit) :
    ComputableInPolyTime (levelLane levelize (nandLane C decoder))
      encLaneCircuitInput encLeveledCircuit ∧
    ComputableInPolyTime (levelLane levelize (fun p => majorityLane C decoder p 0))
      encLaneCircuitInput encLeveledCircuit :=
  let hC := decoder_code_polytime hD
  ⟨level_lane_polytime hL (nand_lane_polytime C hC),
    level_lane_polytime hL (majority_lane_polytime C hC 0)⟩

end LevelledHE.Lib.DecCircuit

end
