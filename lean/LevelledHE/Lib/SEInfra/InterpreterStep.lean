module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Codec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool
import CslibFrontier.Tactic.EncLen

public section

namespace LevelledHE.Lib.SEInfra

open Cslib Turing.MultiTapeTM Turing.MultiTapeTM.Internal
open Turing.MultiTapeTM.Internal.NativeCompiler

/-- The gate's two unary register addresses are framed, and its four truth-table bits follow
them. Unary addresses let the interpreter use a direct linear-time register lookup. -/
@[expose] def encGateAdvice (left right : ℕ) (table : List Bool) : List Bool :=
  encProd encUnary (encProd encUnary encBits) (left, right, table)

/-- Read a gate from its bit word. A missing address decodes as zero, and a missing table bit
reads as false. These conventions make the machine total on arbitrary advice. -/
@[expose] def readGateAdvice (word : List Bool) : ℕ × ℕ × List Bool :=
  ((undelimit word).length, (undelimit (dropDelimited word)).length,
    dropDelimited (dropDelimited word))

@[simp] theorem readGateAdvice_encGateAdvice (left right : ℕ) (table : List Bool) :
    readGateAdvice (encGateAdvice left right table) = (left, right, table) := by
  simp only [readGateAdvice, encGateAdvice, undelimit_encProd, dropDelimited_encProd,
    encUnary_apply, List.length_replicate, encBits_apply]

/-- Evaluate the appropriate entry of a little-endian binary truth table. -/
@[expose] def gateTruth (a b : Bool) (table : List Bool) : Bool :=
  table.getD (if a then if b then 3 else 2 else if b then 1 else 0) false

/-- Latest Boolean output and the register file in its original input and gate order. -/
abbrev GateTrace := Bool × List Bool

abbrev encGateTrace : GateTrace ↪ List Bool := encProd encBool (encList encBool)

/-- The next gate appends its result to the register file and records it for the finalizer. -/
@[expose] def gateNext (a : GateTrace × List Bool) : GateTrace :=
  let (left, right, table) := readGateAdvice a.2
  let output := gateTruth (a.1.2.getD left false) (a.1.2.getD right false) table
  (output, a.1.2 ++ [output])

private def gateDecoder :
    NativeCompiler readGateAdvice encBits (encProd encUnary (encProd encUnary encBits)) :=
  let firstAddr := unaryDecoder.comp undelimitDecoder
  let secondAddr := firstAddr.comp dropDelimitedDecoder
  let table := dropDelimitedDecoder.comp dropDelimitedDecoder
  firstAddr.pair (secondAddr.pair table)

private theorem time_gateDecoder_le (word : List Bool) :
    gateDecoder.time word ≤ 128 * (word.length + 1) := by
  have h0 := length_undelimit_add_dropDelimited_le word
  have h1 := length_undelimit_add_dropDelimited_le (dropDelimited word)
  enc_len [gateDecoder, NativeCompiler.comp, NativeCompiler.pair, encodeFrame,
    unaryDecoder, undelimitDecoder, dropDelimitedDecoder, ofTransducer]

private theorem readGateAdvice_size (word : List Bool) :
    (readGateAdvice word).1 + (readGateAdvice word).2.1 + (readGateAdvice word).2.2.length ≤
      word.length := by
  have h0 := length_undelimit_add_dropDelimited_le word
  have h1 := length_undelimit_add_dropDelimited_le (dropDelimited word)
  simp only [readGateAdvice]
  omega

private theorem time_listHeadD_bool_le (word : List Bool) :
    (listHeadD false encBool).time word ≤ 16 * (encList encBool word).length + 64 := by
  cases h : word.isEmpty <;>
    enc_len [listHeadD, listIsEmpty, listHeadPayload, boolToTest, isEmpty, undelimitDecoder,
      NativeCompiler.ite, NativeCompiler.comp, NativeCompiler.ofInputEq, NativeCompiler.ofOutputEq,
      NativeCompiler.const, ofTransducer, h, encTest_false, encTest_true, id_eq, Bool.false_eq_true,
      ite_false, ite_true]

private theorem time_listGetDUnary_bool_le (word : List Bool) (i : ℕ) :
    (listGetDUnary false encBool).time (word, i) ≤ 128 * (word.length + i + 1) := by
  have h := time_listHeadD_bool_le (word.drop i)
  have hd : (word.drop i).length ≤ word.length := by simp
  simp only [listGetDUnary, NativeCompiler.comp, NativeCompiler.ofOutputEq] at *
  enc_len [dropUnary, takeDropUnary, length_encList_encBool] at h ⊢

private abbrev encTruthArgs : (Bool × Bool) × List Bool ↪ List Bool :=
  encProd (encProd encBool encBool) encBits

private def dropBits : (j : ℕ) → NativeCompiler (fun w : List Bool => w.drop j) encBits encBits
  | 0 => identity encBits
  | j + 1 => ((dropBits j).comp tailDecoder).ofOutputEq fun w => by
      cases w with
      | nil => simp
      | cons => rfl

private def truthBit (j : ℕ) : NativeCompiler
    (fun a : (Bool × Bool) × List Bool => (a.2.drop j).headD false) encTruthArgs encBool :=
  boolDecoder.comp ((dropBits j).comp (second (encProd encBool encBool) encBits))

private theorem time_truthBit_le (table : (Bool × Bool) × List Bool) (j : ℕ) (hj : j ≤ 3) :
    (truthBit j).time table ≤ 256 * (table.2.length + 1) := by
  interval_cases j <;>
    enc_len [truthBit, dropBits, NativeCompiler.comp, identity, second, ofTransducer,
      tailDecoder, boolDecoder, id_eq, List.length_drop, List.drop_zero, List.length_tail,
      NativeCompiler.ofOutputEq, List.drop_drop]

private def truthCompiler : NativeCompiler
    (fun a : (Bool × Bool) × List Bool => gateTruth a.1.1 a.1.2 a.2) encTruthArgs encBool :=
  let pair := first (encProd encBool encBool) encBits
  let a := boolToTest.comp ((first encBool encBool).comp pair)
  let b := boolToTest.comp ((second encBool encBool).comp pair)
  (ite a (ite b (truthBit 3) (truthBit 2)) (ite b (truthBit 1) (truthBit 0))).ofOutputEq
    fun ⟨⟨a, b⟩, table⟩ => by
      cases a <;> cases b <;> simp [gateTruth, List.getD_eq_getElem?_getD]
      cases table <;> rfl

private theorem time_truthCompiler_le (a : (Bool × Bool) × List Bool) :
    truthCompiler.time a ≤ 512 * (a.2.length + 1) := by
  obtain ⟨⟨a, b⟩, table⟩ := a
  have h0 := time_truthBit_le ((a, b), table) 0 (by decide)
  have h1 := time_truthBit_le ((a, b), table) 1 (by decide)
  have h2 := time_truthBit_le ((a, b), table) 2 (by decide)
  have h3 := time_truthBit_le ((a, b), table) 3 (by decide)
  cases a <;> cases b <;>
    enc_len [truthCompiler, NativeCompiler.ite, NativeCompiler.ofOutputEq, NativeCompiler.comp,
      NativeCompiler.first, NativeCompiler.second, ofTransducer, boolToTest, encTest_false,
      encTest_true, id_eq, Bool.false_eq_true, ite_false, ite_true] at h0 h1 h2 h3 ⊢

private abbrev encDecodedGate : ℕ × ℕ × List Bool ↪ List Bool :=
  encProd encUnary (encProd encUnary encBits)

private def gateArguments : NativeCompiler
    (fun a : List Bool × (ℕ × ℕ × List Bool) =>
      ((a.1.getD a.2.1 false, a.1.getD a.2.2.1 false), a.2.2.2))
    (encProd (encList encBool) encDecodedGate) encTruthArgs :=
  let regs := first (encList encBool) encDecodedGate
  let desc := second (encList encBool) encDecodedGate
  let left := (first encUnary (encProd encUnary encBits)).comp desc
  let rightPart := (second encUnary (encProd encUnary encBits)).comp desc
  let right := (first encUnary encBits).comp rightPart
  let table := (second encUnary encBits).comp rightPart
  let fetch := listGetDUnary false encBool
  ((fetch.comp (regs.pair left)).pair (fetch.comp (regs.pair right))).pair table

private theorem time_gateArguments_le (a : List Bool × (ℕ × ℕ × List Bool)) :
    gateArguments.time a ≤ 1024 * (a.1.length + a.2.1 + a.2.2.1 + a.2.2.2.length + 1) := by
  have hl := time_listGetDUnary_bool_le a.1 a.2.1
  have hr := time_listGetDUnary_bool_le a.1 a.2.2.1
  enc_len [gateArguments, NativeCompiler.comp, NativeCompiler.pair, encodeFrame, encDecodedGate,
    NativeCompiler.first, NativeCompiler.second, ofTransducer, length_encList_encBool]

private def outputCompiler : NativeCompiler
    (fun a : GateTrace × List Bool =>
      let (left, right, table) := readGateAdvice a.2
      gateTruth (a.1.2.getD left false) (a.1.2.getD right false) table)
    (encProd encGateTrace encBits) encBool :=
  let state := first encGateTrace encBits
  let regs := (second encBool (encList encBool)).comp state
  let desc := gateDecoder.comp (second encGateTrace encBits)
  truthCompiler.comp (gateArguments.comp (regs.pair desc))

private theorem time_outputCompiler_le (a : GateTrace × List Bool) :
    outputCompiler.time a ≤ 2048 * (a.1.2.length + a.2.length + 1) := by
  have hg := time_gateDecoder_le a.2
  have hs := readGateAdvice_size a.2
  have ha := time_gateArguments_le (a.1.2, readGateAdvice a.2)
  have ht := time_truthCompiler_le
    ((a.1.2.getD (readGateAdvice a.2).1 false, a.1.2.getD (readGateAdvice a.2).2.1 false),
      (readGateAdvice a.2).2.2)
  enc_len [outputCompiler, NativeCompiler.comp, NativeCompiler.pair, encodeFrame, encDecodedGate,
    encGateTrace, NativeCompiler.first, NativeCompiler.second, ofTransducer, length_encList_encBool]
    at hs ha ht ⊢

private def recordOutput : NativeCompiler (fun (a : GateTrace) => (a.1, a.2 ++ [a.1]))
    encGateTrace encGateTrace :=
  let output := first encBool (encList encBool)
  let values := (second encBool (encList encBool)).ofOutputEq
    (encOut := encBits) (g := fun a => encList encBool a.2) fun _ => rfl
  let next := (encodeFrame encBool).comp output
  let appended := (values.append next).ofOutputEq
    (encOut := encList encBool) (g := fun a => a.2 ++ [a.1]) fun a => by
      simp only [encList_append, encList_cons, encList_nil, List.append_nil, encBits_apply]
  output.pair appended

/-- A named, retained machine for one interpreter round. Its clock counts
the framing, lookup and register-file copy. -/
noncomputable def gateNextCompiler :
    NativeCompiler gateNext (encProd encGateTrace encBits) encGateTrace :=
  let state := first encGateTrace encBits
  let values := (second encBool (encList encBool)).comp state
  recordOutput.comp (outputCompiler.pair values)

/-- One gate takes linear time in the lengths of its register file and encoded descriptor. -/
theorem time_gateNextCompiler_le (a : GateTrace × List Bool) :
    gateNextCompiler.time a ≤ 4096 * (a.1.2.length + a.2.length + 1) := by
  have ho := time_outputCompiler_le a
  enc_len [gateNextCompiler, recordOutput, encGateTrace, NativeCompiler.comp,
    NativeCompiler.pair, encodeFrame, NativeCompiler.append, NativeCompiler.ofOutputEq,
    NativeCompiler.first, NativeCompiler.second, ofTransducer, length_encList_encBool]

end LevelledHE.Lib.SEInfra

end
