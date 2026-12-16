module

public import LevelledHE.Lib.GSetupAlt.PhaseTraceMachine
public import LevelledHE.Lib.GSetupAlt.PhaseReversibleMachine
public import LevelledHE.Lib.GLevelled.ProgramFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime P2 G TransitionArithmetic

namespace CommandTrace

instance : LawfulMonad CommandTrace := LawfulMonad.mk' _
  (by
    intro α t
    funext history
    change ((t history).1 ++ [], (t history).2) = _
    rw [List.append_nil])
  (by intros; rfl)
  (by
    intro α β δ t f g
    funext history
    change (((t history).1 ++ (f (t history).2.1 (t history).2.2).1) ++ _, _, _) = _
    simp only [List.append_assoc]
    rfl)

/-- Emit a predetermined list of events and skip its recorded measurement outcomes. -/
def emitEvents (events : List CommandEvent) (count : ℕ) : CommandTrace Unit :=
  fun history => (events, (), history.drop count)

theorem emitEvents_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {events : γ → List CommandEvent} {count : γ → ℕ}
    (he : ComputableInPolyTime events encIn encCommandEvents)
    (hc : ComputableInPolyTime count encIn encUnary) :
    TracePolyTime (fun x => emitEvents (events x) (count x)) encIn (Cslib.Encoding.encSubsingleton Unit) := by
  have h := fst encIn encBits
  exact (he.comp h).prod ((const ()).prod (bitsDropWithInput (snd encIn encBits) (hc.comp h)))

end CommandTrace

namespace ProgramTrace

variable {b width n : ℕ} {α β : Type}

theorem branch_pure (w : Fin n → ℕ) (a : α) :
    branch (b := b) (width := width) w (pure a) = pure a := rfl

theorem branch_bind' (w : Fin n → ℕ) (p : Program b width n α)
    (next : α → Program b width n β) :
    branch w (p >>= next) = (branch w p >>= fun a => branch w (next a)) :=
  branch_bind w p next

theorem branch_map (w : Fin n → ℕ) (p : Program b width n α) (f : α → β) :
    branch w (f <$> p) = (f <$> branch w p) := by
  simpa only [bind_pure_comp, branch_pure] using branch_bind' w p (fun a => pure (f a))

theorem branch_foldlM {ι : Type} (w : Fin n → ℕ) (xs : List ι)
    (step : α → ι → Program b width n α) (init : α) :
    branch w (xs.foldlM step init) = xs.foldlM (fun a i => branch w (step a i)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons i xs ih => simp only [List.foldlM_cons, branch_bind', ih]

theorem branch_mapM {ι : Type} (w : Fin n → ℕ) (xs : List ι) (f : ι → Program b width n α) :
    branch w (xs.mapM f) = xs.mapM (fun i => branch w (f i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.mapM_cons, branch_bind', branch_pure, ih]

theorem branch_forM {ι : Type} (w : Fin n → ℕ) (xs : List ι) (f : ι → Program b width n Unit) :
    branch w (xs.forM f) = xs.forM (fun i => branch w (f i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change branch w (f i >>= fun _ => xs.forM f) = (branch w (f i) >>= fun _ => _)
    rw [branch_bind', ih]

end ProgramTrace

open CommandTrace ProgramTrace

theorem encodedWord {α : Type} {enc : α ↪ List Bool} :
    ComputableInPolyTime (fun a => enc a) enc encBits :=
  id'.of_enc_eq fun _ => rfl

theorem prefixBits {γ : Type} {input : γ ↪ List Bool} {f : γ → List Bool}
    (pre : List Bool) (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun x => pre ++ f x) input encBits :=
  bitsAppend (const pre) hf

theorem hWord_polyTime : ComputableInPolyTime (fun i => gateWord (.h i)) encNat encBits :=
  (prefixBits [false, false, true, false, false] encodedWord).of_enc_eq fun _ => rfl

theorem tWord_polyTime : ComputableInPolyTime (fun i => gateWord (.t i)) encNat encBits :=
  (prefixBits [false, false, true, false, true] encodedWord).of_enc_eq fun _ => rfl

theorem cnotWord_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ => gateWord (.cnot x.1 x.2)) (encProd encNat encNat) encBits :=
  (prefixBits [false, false, true, true] encodedWord).of_enc_eq fun _ => rfl

theorem measureWord_polyTime : ComputableInPolyTime CommandTrace.measureWord encNat encBits :=
  (prefixBits [false, true, false] encodedWord).of_enc_eq fun _ => rfl

theorem actionWord_polyTime : ComputableInPolyTime actionWord (encList encNat) encBits :=
  (prefixBits [true, false, false] encodedWord).of_enc_eq fun _ => rfl

theorem outputWord_polyTime : ComputableInPolyTime outputWord encBits encBits :=
  prefixBits [false, false, false] id'

variable {b width n : ℕ}

theorem branch_gate_h (w : Fin n → ℕ) (i : Fin n) :
    branch (b := b) (width := width) w (Program.applyGate (.h i) i.isLt) =
      emit (gateWord (.h (w i))) := rfl

theorem branch_gate_t (w : Fin n → ℕ) (i : Fin n) :
    branch (b := b) (width := width) w (Program.applyGate (.t i) i.isLt) =
      emit (gateWord (.t (w i))) := rfl

theorem branch_gate_cnot (w : Fin n → ℕ) (i j : Fin n)
    (h : (PaperGate.cnot i j).WellFormed n) :
    branch (b := b) (width := width) w (Program.applyGate (.cnot i j) h) =
      emit (gateWord (.cnot (w i) (w j))) := rfl

theorem branch_measureBit (w : Fin n → ℕ) (i : Fin n) :
    branch (b := b) (width := width) w (Program.measureBit i) =
      read (CommandTrace.measureWord (w i)) := rfl

theorem branch_action (w : Fin n → ℕ) (wires : Fin (b + width + width) ↪ Fin n) :
    branch w (Program.applyAction wires) = emit (actionWord (List.ofFn (w ∘ wires))) := by
  funext history
  simp only [Program.applyAction, ProgramTrace.branch, primitiveWord, emit, List.drop_zero]
  rfl

theorem branch_fusionStep (w : Fin n → ℕ) (i j : Fin n) (h : i ≠ j) :
    branch (b := b) (width := width) w (fusionStep i j h) =
      (emit (gateWord (.cnot (w i) (w j))) >>= fun _ => read (CommandTrace.measureWord (w j))) := rfl

/-- Add a contiguous register offset to a paper gate. -/
def placeGate (base : ℕ) : PaperGate → PaperGate
  | .h i => .h (base + i)
  | .t i => .t (base + i)
  | .cnot i j => .cnot (base + i) (base + j)

def gateEvent (g : PaperGate) : CommandEvent := (gateWord g, 0)

def reversibleEvents (n base : ℕ) (gates : List ReversibleGate) : List CommandEvent :=
  gates.flatMap fun g => if g.WellFormed n then
    g.expand.map fun p => gateEvent (placeGate base p)
  else []

private theorem branch_applyGate_base (base : ℕ) (g : PaperGate) (h : g.WellFormed n) :
    branch (b := b) (width := width) (fun i : Fin n => base + i.val) (Program.applyGate g h) =
      emit (gateWord (placeGate base g)) := by
  cases g <;> rfl

private theorem branch_reversibleStep (base : ℕ) (g : ReversibleGate) (h : g.WellFormed n) :
    branch (b := b) (width := width) (fun i : Fin n => base + i.val)
      (g.expand.attach.forM fun gate => Program.applyGate gate.val (g.expand_wellFormed h gate.property)) =
      emitEvents (g.expand.map fun p => gateEvent (placeGate base p)) 0 := by
  rw [branch_forM]
  simp only [branch_applyGate_base]
  have ha := List.forM_map (m := CommandTrace) (l := g.expand.attach) (g := Subtype.val)
    (f := fun p => emit (gateWord (placeGate base p)))
  change forM g.expand.attach (fun a => emit (gateWord (placeGate base a.val))) = _
  rw [← ha]
  have hm : g.expand.attach.map Subtype.val = g.expand := List.attach_map_subtype_val g.expand
  rw [hm]
  change (g.expand.forM fun p => emit (gateWord (placeGate base p))) = _
  generalize g.expand = gs
  induction gs with
  | nil => rfl
  | cons p ps ih =>
    change (emit (gateWord (placeGate base p)) >>= fun _ =>
        ps.forM fun q => emit (gateWord (placeGate base q))) = _
    rw [ih]
    rfl

theorem branch_applyReversible (base : ℕ) (gates : List ReversibleGate) :
    branch (b := b) (width := width) (fun i : Fin n => base + i.val) (applyReversible gates) =
      emitEvents (reversibleEvents n base gates) 0 := by
  induction gates with
  | nil => rfl
  | cons g gs ih =>
    change branch _ ((if h : g.WellFormed n then
      g.expand.attach.forM fun gate => Program.applyGate gate.val (g.expand_wellFormed h gate.property)
      else pure ()) >>= fun _ => applyReversible gs) = _
    rw [branch_bind']
    by_cases h : g.WellFormed n
    · rw [dite_eq_left h, branch_reversibleStep base g h]
      simp only [ih, reversibleEvents, List.flatMap_cons, ite_eq_left h]
      rfl
    · rw [dite_eq_right h, branch_pure, pure_bind, ih]
      simp only [reversibleEvents, List.flatMap_cons, ite_eq_right h, List.nil_append]

theorem branch_flip (base : ℕ) (i : Fin n) :
    branch (b := b) (width := width) (fun j : Fin n => base + j.val) (Program.flip i) =
      emitEvents ((ReversibleGate.flip (base + i.val)).expand.map gateEvent) 0 := rfl

abbrev encNatPair := encProd encNat encNat
private abbrev encNatTriple := encProd encNat encNatPair
private abbrev encRevSum := encSum encNat (encSum encNatPair encNatTriple)

private def revFields : ReversibleGate → ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))
  | .flip t => .inl t
  | .cnot s t => .inr (.inl (s, t))
  | .toffoli s u t => .inr (.inr (s, u, t))

private theorem revFields_polyTime : ComputableInPolyTime revFields ReversibleGate.enc encRevSum :=
  id'.of_enc_eq (by intro g; cases g <;> rfl)

private theorem eventSeq {γ : Type} {input : γ ↪ List Bool} {word : γ → List Bool}
    {events : γ → List CommandEvent} (hw : ComputableInPolyTime word input encBits)
    (he : ComputableInPolyTime events input encCommandEvents) :
    ComputableInPolyTime (fun x => (word x, 0) :: events x) input encCommandEvents :=
  (cons encCommandEvent).comp ((hw.prod (const 0 (encOut := encUnary))).prod he)

private theorem eventRepeat {γ : Type} {input : γ ↪ List Bool} {word : γ → List Bool}
    {events : γ → List CommandEvent} (k : ℕ) (hw : ComputableInPolyTime word input encBits)
    (he : ComputableInPolyTime events input encCommandEvents) :
    ComputableInPolyTime (fun x => List.replicate k (word x, 0) ++ events x) input encCommandEvents :=
  (listAppend encCommandEvent).comp
    ((ComputableInPolyTime.replicate (const k) (hw.prod (const 0 (encOut := encUnary)))).prod he)

theorem flipEvents_polyTime :
    ComputableInPolyTime (fun t => (ReversibleGate.flip t).expand.map gateEvent)
      encNat encCommandEvents := by
  refine (eventSeq hWord_polyTime (eventRepeat 4 tWord_polyTime (eventSeq hWord_polyTime (const [])))).of_enc_eq ?_
  intro t
  rfl

private theorem cnotEvents_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ => (ReversibleGate.cnot x.1 x.2).expand.map gateEvent)
      encNatPair encCommandEvents :=
  eventSeq cnotWord_polyTime (const [])

private theorem toffoliEvents_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => (ReversibleGate.toffoli x.1 x.2.1 x.2.2).expand.map gateEvent)
      encNatTriple encCommandEvents := by
  have hs := fst encNat encNatPair
  have htail := snd encNat encNatPair
  have hu := htail.fst'
  have ht := htail.snd'
  have htt := tWord_polyTime.comp ht
  have htu := tWord_polyTime.comp hu
  have hts := tWord_polyTime.comp hs
  have hht := hWord_polyTime.comp ht
  have hcut := cnotWord_polyTime.comp (hu.prod ht)
  have hcst := cnotWord_polyTime.comp (hs.prod ht)
  have hcsu := cnotWord_polyTime.comp (hs.prod hu)
  have hsuffix := eventSeq hcst
    (eventSeq htu (eventSeq htt (eventSeq hht (eventSeq hcsu (eventSeq hts
      (eventRepeat 7 htu (eventSeq hcsu (const []))))))))
  have hmiddle := eventSeq hcst (eventSeq htt (eventSeq hcut (eventRepeat 7 htt hsuffix)))
  exact (eventSeq hht (eventSeq hcut (eventRepeat 7 htt hmiddle))).of_enc_eq fun _ => rfl

private def reversibleEventsStep (p : ℕ × ℕ) (g : ReversibleGate) : List CommandEvent :=
  if g.WellFormed p.1 then g.expand.map fun g => gateEvent (placeGate p.2 g) else []

private theorem reversibleEventsStep_polyTime :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ReversibleGate => reversibleEventsStep x.1 x.2)
      (encProd encNatPair ReversibleGate.enc) encCommandEvents := by
  have heq {γ : Type} {input : γ ↪ List Bool} {i j : γ → ℕ}
      (hi : ComputableInPolyTime i input encNat) (hj : ComputableInPolyTime j input encNat) :=
    hi.decide_ne hj
  have hflip : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => reversibleEventsStep x.1 (.flip x.2))
      (encProd encNatPair encNat) encCommandEvents := by
    let h := fst encNatPair encNat
    let ht := snd encNatPair encNat
    refine (ite' (binary_lt' ht h.fst') (flipEvents_polyTime.comp (binary_add' h.snd' ht)) (const [])).of_enc_eq ?_
    intro x
    simp [reversibleEventsStep, ReversibleGate.WellFormed, ReversibleGate.expand, gateEvent, placeGate]
  have hcnot : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => reversibleEventsStep x.1 (.cnot x.2.1 x.2.2))
      (encProd encNatPair encNatPair) encCommandEvents := by
    let h := fst encNatPair encNatPair
    let hst := snd encNatPair encNatPair
    let hs := hst.fst'
    let ht := hst.snd'
    refine (ite' (bool_and' (binary_lt' hs h.fst') (bool_and' (binary_lt' ht h.fst') (heq hs ht)))
      (cnotEvents_polyTime.comp ((binary_add' h.snd' hs).prod (binary_add' h.snd' ht))) (const [])).of_enc_eq ?_
    intro x
    simp [reversibleEventsStep, ReversibleGate.WellFormed, ReversibleGate.expand, placeGate]
  have htoffoli : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => reversibleEventsStep x.1 (.toffoli x.2.1 x.2.2.1 x.2.2.2))
      (encProd encNatPair encNatTriple) encCommandEvents := by
    let h := fst encNatPair encNatTriple
    let hargs := snd encNatPair encNatTriple
    let hs := hargs.fst'
    let hu := hargs.snd'.fst'
    let ht := hargs.snd'.snd'
    let htest := bool_and' (binary_lt' hs h.fst')
      (bool_and' (binary_lt' hu h.fst') (bool_and' (binary_lt' ht h.fst')
        (bool_and' (heq hs hu) (bool_and' (heq hs ht) (heq hu ht)))))
    refine (ite' htest (toffoliEvents_polyTime.comp
      ((binary_add' h.snd' hs).prod ((binary_add' h.snd' hu).prod (binary_add' h.snd' ht))))
      (const [])).of_enc_eq ?_
    intro x
    simp [reversibleEventsStep, ReversibleGate.WellFormed, ReversibleGate.expand, placeGate]
  have hother := sumElimSnd (left := fun p (x : ℕ × ℕ) => reversibleEventsStep p (.cnot x.1 x.2))
    (right := fun p (x : ℕ × ℕ × ℕ) => reversibleEventsStep p (.toffoli x.1 x.2.1 x.2.2)) hcnot htoffoli
  have hall := sumElimSnd (left := fun p x => reversibleEventsStep p (.flip x))
    (right := fun p (x : (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) => x.elim (fun a => reversibleEventsStep p (.cnot a.1 a.2))
      (fun a => reversibleEventsStep p (.toffoli a.1 a.2.1 a.2.2))) hflip hother
  have h := fst encNatPair ReversibleGate.enc
  have hg := revFields_polyTime.comp (snd encNatPair ReversibleGate.enc)
  refine (hall.comp (h.prod hg)).of_enc_eq ?_
  rintro ⟨⟨n, base⟩, g⟩
  cases g <;> rfl

/-- Compile a local reversible gate list as placed elementary commands. -/
theorem reversibleEvents_polyTime :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × List ReversibleGate => reversibleEvents x.1.1 x.1.2 x.2)
      (encProd encNatPair encReversibleGates) encCommandEvents :=
  flatMapWith reversibleEventsStep_polyTime (fst encNatPair encReversibleGates)
    (snd encNatPair encReversibleGates)

end LevelledHE.Lib.GSetupAlt
end
