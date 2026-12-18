module

public import LevelledHE.Defs.Adversary
public import LevelledHE.Lib.SEInfra.InterpreterStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BitListCodec
import CslibFrontier.Tactic.EncLen

public section

namespace LevelledHE.Lib.SEInfra

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Turing.MultiTapeTM.Internal
open Turing.MultiTapeTM.Internal.NativeCompiler

private abbrev TraceInput := GateTrace × List (List Bool)

private abbrev encTraceInput : TraceInput ↪ List Bool := encProd encGateTrace (encList encBits)

private def emitNothing := NativeCompiler.const (encProd encGateTrace encBits) encUnit ()

private def finishTrace := first encBool (encList encBool)

private noncomputable def traceSMax (a : TraceInput) : ℕ :=
  let K := streamFoldPairTapeCount gateNextCompiler emitNothing finishTrace
  (Finset.range a.2.length).sup fun j =>
    if hj : j < a.2.length then
      let pair := (streamState a.1 gateNext a.2 j, a.2[j])
      inputFromWordWorkspace K emitNothing pair +
        onWordsWorkspace K (streamFramedNext gateNextCompiler) pair
    else 0

private def traceLMax (a : TraceInput) : ℕ :=
  max
    ((Finset.range (a.2.length + 1)).sup fun j =>
      (encGateTrace (streamState a.1 gateNext a.2 j)).length)
    ((Finset.range a.2.length).sup fun j => (a.2.getD j []).length)

/-- Evaluating the gate words starts with the given register file and returns the latest output. -/
@[expose] def runGateTrace (a : GateTrace × List (List Bool)) : Bool :=
  (a.2.foldl (fun state gate => gateNext (state, gate)) a.1).1

private noncomputable def gateTraceCompiler : NativeCompiler runGateTrace encTraceInput encBool :=
  streamFoldPair gateNextCompiler emitNothing finishTrace
    (sMax := traceSMax) (lMax := traceLMax)
    (fun a => by
      simp only [Function.const_apply, encUnit_apply, streamEmit_const_nil,
        List.nil_append, runGateTrace, streamState, List.take_length])
    (fun a j hj => Finset.le_sup_of_le (Finset.mem_range.mpr hj) (by simp only [hj, dite_true]; rfl))
    (fun a j hj => le_max_of_le_left <|
      Finset.le_sup (f := fun j => (encGateTrace (streamState a.1 gateNext a.2 j)).length)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    (fun a j hj => le_max_of_le_right <|
      Finset.le_sup_of_le (Finset.mem_range.mpr hj) (by simp only [encBits_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, le_rfl]))

private theorem streamState_gateNext_length (state : GateTrace) (gates : List (List Bool))
    (j : ℕ) (hj : j ≤ gates.length) :
    (streamState state gateNext gates j).2.length = state.2.length + j := by
  induction j with
  | zero => simp only [streamState_zero, Nat.add_zero]
  | succ j ih =>
      have hj' : j < gates.length := by omega
      rw [streamState_succ _ _ _ hj']
      simp only [gateNext, List.length_append, List.length_singleton, ih hj'.le, Nat.add_assoc]

private theorem time_gateTraceRound_le (a : TraceInput) (j : ℕ) (hj : j < a.2.length)
    (b : ℕ) (hb : a.2[j].length ≤ b) :
    streamFoldPairRoundCost gateNextCompiler emitNothing a j ≤
      8192 * (a.1.2.length + a.2.length + b + 1) := by
  have hcurrent := streamState_gateNext_length a.1 a.2 j hj.le
  have hnext := streamState_gateNext_length a.1 a.2 (j + 1) (by omega)
  have hstep := time_gateNextCompiler_le (streamState a.1 gateNext a.2 j, a.2[j])
  change _ ≤ 4096 * ((streamState a.1 gateNext a.2 j).2.length + a.2[j].length + 1) at hstep
  rw [hcurrent] at hstep
  enc_len [streamFoldPairRoundCost, hj, dite_true, inputFromWordTime, onWordsTime, streamFramedNext,
    emitNothing, NativeCompiler.const, NativeCompiler.comp, encodeFrame, encUnit_apply, encGateTrace,
    ← streamState_succ a.1 gateNext a.2 hj, length_encList_encBool, hcurrent, hnext]

private theorem time_gateTraceCompiler_le (a : TraceInput) (b : ℕ)
    (hb : ∀ gate ∈ a.2, gate.length ≤ b) :
    gateTraceCompiler.time a ≤
      16384 * (a.1.2.length + a.2.length + (encList encBits a.2).length +
        a.2.length * (a.1.2.length + a.2.length + b + 1) + 1) := by
  have hsum := Finset.sum_le_sum (s := Finset.range a.2.length)
    (f := streamFoldPairRoundCost gateNextCompiler emitNothing a)
    (g := fun _ => 8192 * (a.1.2.length + a.2.length + b + 1))
    (fun j hj =>
      have hj' := Finset.mem_range.mp hj
      time_gateTraceRound_le a j hj' b (hb a.2[j] (List.getElem_mem hj')))
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  rw [← Nat.mul_assoc, Nat.mul_comm a.2.length 8192, Nat.mul_assoc] at hsum
  have hfinal := streamState_gateNext_length a.1 a.2 a.2.length le_rfl
  change streamFoldPairTime gateNextCompiler emitNothing finishTrace a ≤ _
  enc_len [streamFoldPairTime, streamUnframedFinish, NativeCompiler.comp, inputFromWordTime,
    undelimitValue, finishTrace, NativeCompiler.first, ofTransducer, encGateTrace,
    encDelimited_apply, length_encList_encBool, hfinal]

private def frameRegisters : NativeCompiler (id : List Bool → List Bool) encBits (encList encBool) :=
  let frame : NativeCompiler (fun w : List Bool => bitsToBoolListT.run bitsToBoolListT.q₀ w)
      encBits encBits := ofTransducer bitsToBoolListT Universal.eBit fun _ => rfl
  (frame.comp (encodeFrame encBits)).ofOutputEq fun w =>
    (bitsToBoolListT_run w).symm

private def prepareInterpreter :
    NativeCompiler (fun a : (ℕ × List Bool) × List Bool => ((false, a.2), frames a.1.2))
      encAdvisedInput encTraceInput :=
  let context := first (encProd encUnary encBits) encBits
  let advice := (second encUnary encBits).comp context
  let word := second (encProd encUnary encBits) encBits
  let initial := (NativeCompiler.const encAdvisedInput encBool false).pair (frameRegisters.comp word)
  initial.pair (framesDecoder.comp advice)

/-- The same deterministic machine interprets every advised input. It ignores the unary parameter,
uses the raw word as the initial register file, and parses the gate instructions from the advice. -/
noncomputable def booleanCircuitInterpreter : AdvisedTest where
  run a := pure (runGateTrace ((false, a.2), frames a.1.2))
  time := (gateTraceCompiler.comp prepareInterpreter).time
  realized := (gateTraceCompiler.comp prepareInterpreter).computableInTimeAndSpace.computesInTimeOn

private theorem frames_encodedGates (gates : List (List Bool)) :
    frames (encList encBits gates) = gates := by
  rw [frames_encList]
  exact List.map_id gates

/-- On well-framed advice the interpreter evaluates the listed gates in order. -/
theorem booleanCircuitInterpreter_eval_gates (ell : ℕ) (word : List Bool) (gates : List (List Bool)) :
    ProbComp.eval (booleanCircuitInterpreter.atSize ell (encList encBits gates) word) =
      PMF.pure (runGateTrace ((false, word), gates)) := by
  rw [AdvisedTest.atSize, booleanCircuitInterpreter, ProbComp.eval_pure, frames_encodedGates]

/-- The explicit scan clock for encoded gates, including the unary parameter, framing, register
copies, gate operations and final output. -/
theorem booleanCircuitInterpreter_time_le (ell : ℕ) (word : List Bool)
    (gates : List (List Bool)) (b : ℕ) (hb : ∀ gate ∈ gates, gate.length ≤ b) :
    booleanCircuitInterpreter.time ((ell, encList encBits gates), word) ≤
      32768 * (1 + ell + word.length + gates.length + (encList encBits gates).length +
        gates.length * (word.length + gates.length + b + 1)) := by
  have htrace := time_gateTraceCompiler_le ((false, word), gates) b hb
  change _ ≤ 16384 * (word.length + gates.length + (encList encBits gates).length +
    gates.length * (word.length + gates.length + b + 1) + 1) at htrace
  change (gateTraceCompiler.comp prepareInterpreter).time ((ell, encList encBits gates), word) ≤ _
  enc_len [NativeCompiler.comp, prepareInterpreter, frameRegisters, NativeCompiler.pair,
    NativeCompiler.first, NativeCompiler.second, NativeCompiler.const, NativeCompiler.ofOutputEq,
    ofTransducer, encodeFrame, framesDecoder, frames_encodedGates, encTraceInput, encGateTrace,
    length_encList_encBool, encAdvisedInput, encAdvisedInputWith, id_eq]

end LevelledHE.Lib.SEInfra

end
