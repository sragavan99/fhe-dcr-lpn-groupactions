module

public import LevelledHE.Lib.GSetupAlt.PhaseTraceLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G P2
open CommandTrace

theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

/-- The natural wire numbers of a contiguous register. -/
def placedWires (base count : ℕ) : List ℕ :=
  (List.range count).map (base + ·)

theorem placedWires_ofFn (base count : ℕ) :
    List.ofFn (fun i : Fin count => base + i.val) = placedWires base count := by
  rw [List.ofFn_eq_map, placedWires, ← finRange_values, List.map_map]
  rfl

theorem placedWires_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ => placedWires x.1 x.2)
      (encProd encNat encUnary) (encList encNat) :=
  mapWith (binary_add' (fst encNat encUnary) (unary_to_binary.comp (snd encNat encUnary)))
    (fst encNat encUnary) (range.comp (snd encNat encUnary))

theorem bind_emitEvents (e₁ e₂ : List CommandEvent) (n₁ n₂ : ℕ) :
    (emitEvents e₁ n₁ >>= fun _ => emitEvents e₂ n₂) = emitEvents (e₁ ++ e₂) (n₁ + n₂) := by
  funext history
  change (e₁ ++ e₂, (), (history.drop n₁).drop n₂) = (e₁ ++ e₂, (), history.drop (n₁ + n₂))
  rw [List.drop_drop]

theorem emit_eq_emitEvents (word : List Bool) : emit word = emitEvents [(word, 0)] 0 := rfl

theorem forM_emitEvents {α : Type} (xs : List α) (es : α → List CommandEvent) :
    (xs.forM fun a => emitEvents (es a) 0) = emitEvents (xs.flatMap es) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (emitEvents (es x) 0 >>= fun _ => xs.forM fun a => emitEvents (es a) 0) = _
    rw [ih, bind_emitEvents]
    rfl

/-- Flip a placed wire with the exact six-gate expansion. -/
def flipTrace (wire : ℕ) : CommandTrace Unit :=
  emitEvents ((ReversibleGate.flip wire).expand.map gateEvent) 0

theorem flipTrace_polyTime :
    TracePolyTime flipTrace encNat (Cslib.Encoding.encSubsingleton Unit) :=
  emitEvents_polyTime flipEvents_polyTime (const 0)

/-- Placed point-load events for one bit pair. -/
def pointLoadEventsBit (control target : ℕ) (first second : Bool) : List CommandEvent :=
  (if first then (ReversibleGate.flip target).expand.map gateEvent else []) ++
    (if first ^^ second then [gateEvent (.cnot control target)] else [])

private abbrev encBitPair := encProd encBool encBool
private abbrev encLoadBit := encProd encNatPair encBitPair

private theorem pointLoadEventsBit_polyTime :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × Bool × Bool =>
      pointLoadEventsBit x.1.1 x.1.2 x.2.1 x.2.2) encLoadBit encCommandEvents := by
  have hw := fst encNatPair encBitPair
  have hb := snd encNatPair encBitPair
  have hf := ComputableInPolyTime.comp flipTrace_polyTime (hw.snd'.prod (const [] (encOut := encBits)))
  have hc := (cons encCommandEvent).comp
    (((cnotWord_polyTime.comp hw).prod (const 0 (encOut := encUnary))).prod (const []))
  have hgate := ite' (bool_xor.comp hb) hc (const [])
  exact (listAppend encCommandEvent).comp ((ite' hb.fst' hf.fst' (const [])).prod hgate)

def pointLoadEvents (b width base : ℕ) (word : List Bool) : List CommandEvent :=
  (List.range width).flatMap fun i =>
    pointLoadEventsBit base (base + (1 + (b + i))) (word[i]?.getD false) (word[width + i]?.getD false)

abbrev PointTraceInput := ℕ × ℕ × ℕ × List Bool
abbrev encPointTraceInput : PointTraceInput ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encNat encBits))

theorem pointLoadEvents_polyTime :
    ComputableInPolyTime (fun x : PointTraceInput => pointLoadEvents x.1 x.2.1 x.2.2.1 x.2.2.2)
      encPointTraceInput encCommandEvents := by
  have hx := fst encPointTraceInput encUnary
  have hi := snd encPointTraceInput encUnary
  have hleft := bitsGetDWithInput hx.snd'.snd'.snd' hi false
  have hright := bitsGetDWithInput hx.snd'.snd'.snd'
    (unary_add' hx.snd'.fst' hi) false
  have hbase := hx.snd'.snd'.fst'
  have ht := binary_add' hbase (binary_add' (const 1)
    (unary_to_binary.comp (unary_add' hx.fst' hi)))
  have ha := (id' (encIn := encPointTraceInput)).snd'.fst'
  exact flatMapWith (pointLoadEventsBit_polyTime.comp ((hbase.prod ht).prod (hleft.prod hright)))
    id' (range.comp ha)

private theorem branch_pointLoadStep {b width : ℕ} (base : ℕ) (pair : RawPointPair width)
    (i : Fin width) :
    let control := phaseRunWire b width
    let target : Fin (phaseRunQubits b width) :=
      (Fin.natAddEmb b).trans ((Fin.castAddEmb width).trans (Fin.natAddEmb 1)) i
    ProgramTrace.branch (b := b) (width := width) (fun j => base + j.val)
      (do
        if pair.1 i then Program.flip target
        if pair.1 i ^^ pair.2 i then
          Program.applyGate (.cnot control target) ⟨control.isLt, target.isLt, by
            change 0 ≠ 1 + (b + i.val)
            omega⟩) =
      emitEvents (pointLoadEventsBit base (base + (1 + (b + i.val))) (pair.1 i) (pair.2 i)) 0 := by
  dsimp only
  cases pair.1 i <;> cases pair.2 i <;> simp [pointLoadEventsBit]
  all_goals rfl

theorem branch_writeControlledPoint {b width : ℕ} (base : ℕ) (pair : RawPointPair width)
    (word : List Bool) (hpair : ∀ i : Fin width,
      pair.1 i = word[i.val]?.getD false ∧ pair.2 i = word[width + i.val]?.getD false) :
    ProgramTrace.branch (b := b) (width := width) (fun i => base + i.val) (writeControlledPoint pair) =
      emitEvents (pointLoadEvents b width base word) 0 := by
  rw [writeControlledPoint, ProgramTrace.branch_forM]
  refine (congrArg (List.forM (List.finRange width))
    (funext (branch_pointLoadStep (b := b) base pair))).trans ?_
  rw [forM_emitEvents, pointLoadEvents, ← finRange_values, List.flatMap_map]
  congr 2
  funext i
  rw [(hpair i).1, (hpair i).2]

/-- Measuring a word and discarding its value consumes its bits and retains the commands. -/
theorem branch_measureWord_discard {b width n : ℕ} (w : Fin n → ℕ) {m : ℕ}
    (wires : Fin m → Fin n) :
    ProgramTrace.branch (b := b) (width := width) w (Program.measureWord wires >>= fun _ => pure ()) =
      emitEvents ((List.ofFn (w ∘ wires)).map fun i => (CommandTrace.measureWord i, 1)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Program.measureWord]
    simp only [bind_assoc, pure_bind, ProgramTrace.branch_bind', branch_measureBit, List.ofFn_succ,
      List.map_cons]
    rw [← ProgramTrace.branch_bind', ih]
    funext history
    change ((CommandTrace.measureWord (w (wires 0)), 1) :: _, (), (history.drop 1).drop m) =
      (_, (), history.drop (m + 1))
    rw [List.drop_drop, Nat.add_comm 1 m]
    rfl

/-- Chronological replay of the controlled point load, action, unload, and measurements. -/
def trialPointTrace (b width base : ℕ) (word : List Bool) : CommandTrace Unit := do
  emit (gateWord (.h base))
  emitEvents (pointLoadEvents b width base word) 0
  emit (actionWord (placedWires (base + 1) (b + width + width)))
  emitEvents (pointLoadEvents b width base word) 0
  emitEvents ((placedWires (base + (1 + (b + width))) width).map
    fun i => (CommandTrace.measureWord i, 1)) width

theorem branch_trialPointProgram {b width : ℕ} (base : ℕ) (pair : RawPointPair width)
    (word : List Bool) (hpair : ∀ i : Fin width,
      pair.1 i = word[i.val]?.getD false ∧ pair.2 i = word[width + i.val]?.getD false) :
    ProgramTrace.branch (fun i => base + i.val) (trialPointProgram b width pair) =
      trialPointTrace b width base word := by
  let w (i : Fin (phaseRunQubits b width)) := base + i.val
  let action : Fin (b + width + width) ↪ Fin (phaseRunQubits b width) := Fin.natAddEmb 1
  let target := (Fin.natAddEmb (b + width)).trans action
  have ha := branch_action w action
  have hm := branch_measureWord_discard (b := b) (width := width) w target
  simp only [ProgramTrace.branch_bind'] at hm
  change ProgramTrace.branch w (trialPointProgram b width pair) = _
  unfold trialPointProgram
  have hl : ProgramTrace.branch w (writeControlledPoint pair) =
      emitEvents (pointLoadEvents b width base word) 0 :=
    branch_writeControlledPoint base pair word hpair
  simp only [ProgramTrace.branch_bind', branch_gate_h]
  erw [ha, hm, hl]
  unfold trialPointTrace
  have h₁ : w ∘ action = fun i => base + 1 + i.val := by
    funext i
    change base + (1 + i.val) = base + 1 + i.val
    omega
  have h₂ : w ∘ target = fun i => base + (1 + (b + width)) + i.val := by
    funext i
    change base + (1 + (b + width + i.val)) = base + (1 + (b + width)) + i.val
    omega
  rw [h₁, h₂, placedWires_ofFn, placedWires_ofFn]
  rfl


theorem trialPointTrace_remaining (b width base : ℕ) (word : List Bool) :
    Remaining (trialPointTrace b width base word) := by
  unfold trialPointTrace
  exact (remaining_emit _).bind (fun _ => (remaining_emitEvents _ _).bind (fun _ =>
    (remaining_emit _).bind (fun _ => (remaining_emitEvents _ _).bind (fun _ =>
      remaining_emitEvents _ _))))

theorem trialPointTrace_polyTime :
    TracePolyTime (fun x : PointTraceInput => trialPointTrace x.1 x.2.1 x.2.2.1 x.2.2.2)
      encPointTraceInput (Cslib.Encoding.encSubsingleton Unit) := by
  have hx := id' (encIn := encPointTraceInput)
  have hw := hx.snd'.fst'
  have hb := hx.snd'.snd'.fst'
  have hp := TracePolyTime.emit (hWord_polyTime.comp hb)
  have hload := emitEvents_polyTime pointLoadEvents_polyTime (const 0)
  have ha := TracePolyTime.emit (actionWord_polyTime.comp (placedWires_polyTime.comp
    ((binary_add' hb (const 1)).prod (unary_add' (unary_add' hx.fst' hw) hw))))
  have hbase := binary_add' hb (binary_add' (const 1) (unary_to_binary.comp (unary_add' hx.fst' hw)))
  have htargets := placedWires_polyTime.comp (hbase.prod hw)
  have hmeasure := emitEvents_polyTime
    ((ComputableInPolyTime.map (measureWord_polyTime.prod (const 1 (encOut := encUnary)))).comp htargets) hw
  let encUnit := Cslib.Encoding.encSubsingleton Unit
  have seq {f g : PointTraceInput → CommandTrace Unit}
      (hf : TracePolyTime f encPointTraceInput encUnit) (hg : TracePolyTime g encPointTraceInput encUnit) :
      TracePolyTime (fun x => f x >>= fun _ => g x) encPointTraceInput encUnit :=
    hf.bind (body := fun x _ => g x) (hg.comp (fst encPointTraceInput encUnit))
  exact seq hp (seq hload (seq ha (seq hload hmeasure)))

end LevelledHE.Lib.GSetupAlt
end
