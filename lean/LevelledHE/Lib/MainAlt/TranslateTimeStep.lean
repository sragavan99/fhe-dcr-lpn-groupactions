module

public import LevelledHE.Lib.MainAlt.TranslateTimeCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

/-! Polynomial-time lookup, gate emission, and output selection for the NAND translation. -/

@[expose] public section

namespace LevelledHE.Lib.MainAlt

open Cslib Cslib.Circuits LevelledHE.Lib.Main
open Turing.MultiTapeTM ComputableInPolyTime

abbrev encWireValue : WireValue ↪ List Bool := encSum encBool encNat
abbrev encNandGateCode : NandGateCode ↪ List Bool := Circuit.encGate encNandOp
abbrev encTranslationState : TranslationState ↪ List Bool :=
  encProd (encList encNandGateCode) (encList encWireValue)
abbrev encTranslationInput : TranslationInput ↪ List Bool := encProd encUnary Boolean.encCode
abbrev encTranslationOutput : TranslationOutput ↪ List Bool :=
  encSum encBool (encProd encUnary (Circuit.encCode encNandOp))

theorem computableInPolyTime_readWire {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {values : α → List WireValue} {i : α → ℕ}
    (hn : ComputableInPolyTime n enc encNat) (hvalues : ComputableInPolyTime values enc (encList encWireValue))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => readWire (n x) (values x) (i x)) enc encWireValue := by
  unfold readWire
  exact ite_decide (binary_lt' hi hn) ((sumInr encBool encNat).comp hi)
    (listGetD_binary (.inl false) hvalues (binary_sub' hi hn))

private def isConst : WireValue → Bool := Sum.elim (fun _ => true) (fun _ => false)
private def constBit : WireValue → Bool := Sum.elim id (fun _ => false)
private def wireIndex : WireValue → ℕ := Sum.elim (fun _ => 0) id

private theorem isConst_time : ComputableInPolyTime isConst encWireValue encBool :=
  sumElim (.const true) (.const false)

private theorem constBit_time : ComputableInPolyTime constBit encWireValue encBool :=
  sumElim id' (.const false)

private theorem wireIndex_time : ComputableInPolyTime wireIndex encWireValue encNat :=
  sumElim (.const 0) id'

private def emitUnary (base : ℕ) (u : WireValue) : List NandGateCode × WireValue :=
  if isConst u then ([], .inl (!constBit u))
  else emitFolded base (.neg (wireIndex u))

private def emitBinary (isOr : Bool) (base : ℕ) (u v : WireValue) : List NandGateCode × WireValue :=
  if isConst u then
    if constBit u = isOr then ([], .inl isOr) else ([], v)
  else if isConst v then
    if constBit v = isOr then ([], .inl isOr) else ([], u)
  else if isOr then
    emitFolded base (.disj (wireIndex u) (wireIndex v))
  else
    emitFolded base (.conj (wireIndex u) (wireIndex v))

private def chooseEmission (base op : ℕ) (u v : WireValue) : List NandGateCode × WireValue :=
  if op = 0 then ([], .inl false)
  else if op = 1 then ([], .inl true)
  else if op = 2 then emitUnary base u
  else if op = 3 then emitBinary false base u v
  else emitBinary true base u v

private theorem chooseEmission_eq (base : ℕ) (op : Boolean.Op) (ws : ℕ → WireValue) :
    chooseEmission base op.toNat (ws 0) (ws 1) = emitFolded base (foldGate op fun i => ws i) := by
  cases op with
  | const b => cases b <;> rfl
  | not =>
    change _ = emitFolded base (FoldedGate.not (ws 0))
    cases ws 0 <;> rfl
  | and =>
    change _ = emitFolded base (FoldedGate.and (ws 0) (ws 1))
    rcases ws 0 with (b₀ | u) <;> rcases ws 1 with (b₁ | v) <;>
      (try cases b₀) <;> (try cases b₁) <;> rfl
  | or =>
    change _ = emitFolded base (FoldedGate.or (ws 0) (ws 1))
    rcases ws 0 with (b₀ | u) <;> rcases ws 1 with (b₁ | v) <;>
      (try cases b₀) <;> (try cases b₁) <;> rfl

private abbrev encEmission : (List NandGateCode × WireValue) ↪ List Bool :=
  encProd (encList encNandGateCode) encWireValue

private theorem emitUnary_time :
    ComputableInPolyTime (fun x : ℕ × WireValue => emitUnary x.1 x.2)
      (encProd encNat encWireValue) encEmission := by
  have hb := isConst_time.comp (snd encNat encWireValue)
  have hc := constBit_time.comp (snd encNat encWireValue)
  have hw := wireIndex_time.comp (snd encNat encWireValue)
  polytime [emitUnary, emitFolded]

private theorem emitBinary_time (isOr : Bool) :
    ComputableInPolyTime (fun x : ℕ × (WireValue × WireValue) => emitBinary isOr x.1 x.2.1 x.2.2)
      (encProd encNat (encProd encWireValue encWireValue)) encEmission := by
  have hu := (snd encNat (encProd encWireValue encWireValue)).fst'
  have hv := (snd encNat (encProd encWireValue encWireValue)).snd'
  have huConst := isConst_time.comp hu
  have hvConst := isConst_time.comp hv
  have huBit := constBit_time.comp hu
  have hvBit := constBit_time.comp hv
  have huWire := wireIndex_time.comp hu
  have hvWire := wireIndex_time.comp hv
  cases isOr <;> polytime [emitBinary, emitFolded]

private theorem chooseEmission_time :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × (WireValue × WireValue) =>
      chooseEmission x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encNat encUnary) (encProd encWireValue encWireValue)) encEmission := by
  have hbase := (fst (encProd encNat encUnary) (encProd encWireValue encWireValue)).fst'
  have hop := (fst (encProd encNat encUnary) (encProd encWireValue encWireValue)).snd'
  have hu := (snd (encProd encNat encUnary) (encProd encWireValue encWireValue)).fst'
  have hboth := snd (encProd encNat encUnary) (encProd encWireValue encWireValue)
  have hn := emitUnary_time.comp (hbase.prod hu)
  have ha := (emitBinary_time false).comp (hbase.prod hboth)
  have ho := (emitBinary_time true).comp (hbase.prod hboth)
  polytime [chooseEmission]

private theorem op_toNat_time : ComputableInPolyTime Boolean.Op.toNat Boolean.encOp encUnary :=
  of_eq fun _ => rfl

abbrev encStepInput : ((ℕ × TranslationState) × BooleanGateCode) ↪ List Bool :=
  encProd (encProd encUnary encTranslationState) Boolean.encGate

/-- A uniform polynomial-time certificate for the translation of one source gate. -/
theorem computableInPolyTime_translateStep :
    ComputableInPolyTime
      (fun x : (ℕ × TranslationState) × BooleanGateCode => translateStep x.1.1 x.1.2 x.2)
      encStepInput encTranslationState := by
  have hpar := fst (encProd encUnary encTranslationState) Boolean.encGate
  have hg := snd (encProd encUnary encTranslationState) Boolean.encGate
  have hstate := hpar.snd'
  have hn := unary_to_binary.comp hpar.fst'
  have hvalues := hstate.snd'
  have hlines := hstate.fst'
  have hbase := binary_add' hn (unary_to_binary.comp hlines.length_list')
  have hop := op_toNat_time.comp hg.fst'
  have hargs := hg.snd'
  have hu := computableInPolyTime_readWire hn hvalues (listGetD_binary 0 hargs (.const 0))
  have hv := computableInPolyTime_readWire hn hvalues (listGetD_binary 0 hargs (.const 1))
  have hnext := chooseEmission_time.comp ((hbase.prod hop).prod (hu.prod hv))
  have hgates := listAppend' hlines hnext.fst'
  have hbit : ComputableInPolyTime
      (fun x : (ℕ × TranslationState) × BooleanGateCode =>
        [(chooseEmission (x.1.1 + x.1.2.1.length) x.2.1.toNat
          (readWire x.1.1 x.1.2.2 (x.2.2.getD 0 0))
          (readWire x.1.1 x.1.2.2 (x.2.2.getD 1 0))).2]) encStepInput
        (encList encWireValue) := by
    have _ := hnext.snd'
    polytime
  refine (hgates.prod (listAppend' hvalues hbit)).of_enc_eq fun x => ?_
  simp only [Function.comp_apply, translateStep]
  rw [chooseEmission_eq (x.1.1 + x.1.2.1.length) x.2.1
    (fun j => readWire x.1.1 x.1.2.2 (x.2.2.getD j 0))]

/-- Select and encode the constant or retained output wire in polynomial time. -/
theorem computableInPolyTime_finishTranslation {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {state : α → TranslationState} {i : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime state enc encTranslationState) (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => finishTranslation (n x) (state x) (i x)) enc
      encTranslationOutput := by
  have hr := computableInPolyTime_readWire (unary_to_binary.comp hn) hs.snd' hi
  have hb : ComputableInPolyTime (fun p : α × Bool => (Sum.inl p.2 : TranslationOutput))
      (encProd enc encBool) encTranslationOutput :=
    (sumInl _ _).comp (snd _ _)
  have hw : ComputableInPolyTime
      (fun p : α × ℕ => (Sum.inr (n p.1, (state p.1).1, [p.2]) : TranslationOutput))
      (encProd enc encNat) encTranslationOutput := by
    have _ := hn.comp (fst enc encNat)
    have _ := hs.fst'.comp (fst enc encNat)
    polytime
  refine (sumElimWithInput (left := fun _ b => (Sum.inl b : TranslationOutput))
    (right := fun x w => (Sum.inr (n x, (state x).1, [w]) : TranslationOutput))
    hr hb hw).of_enc_eq fun x => ?_
  dsimp only [finishTranslation, Function.comp_apply]
  cases readWire (n x) (state x).2 (i x) <;> rfl

end LevelledHE.Lib.MainAlt

end
