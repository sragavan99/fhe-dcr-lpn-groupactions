module

public import LevelledHE.Lib.GSetupAlt.PhaseTermTrace
public import LevelledHE.Lib.GSetupAlt.PhaseFormat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G P2
open CommandTrace (emit gateWord Remaining)

abbrev PlacedPhaseInput := PhaseFields × ℕ
abbrev encPlacedPhaseInput : PlacedPhaseInput ↪ List Bool := encProd encPhaseFieldsUnary encNat
abbrev PhaseCapInput := PlacedPhaseInput × ℕ
abbrev encPhaseCapInput : PhaseCapInput ↪ List Bool := encProd encPlacedPhaseInput encUnary

def placedTerm (x : PlacedPhaseInput) (cap i : ℕ) : PhaseTermContext :=
  let p := x.1
  let term := p.terms.getD i ([], 0)
  let base := x.2 + (1 + i * (cap * rawTrialQubits p.b p.width))
  ((p.b, p.order, p.width, base, term.1), p.J, x.2, term.2)

def phaseTermAt (x : PhaseCapInput) (i : ℕ) : CommandTrace (Option ℤ) :=
  phaseTermTrace (placedTerm x.1 x.2 i) x.2

def finishTerm (header : ℤ) (label : Option ℤ) : ℤ ⊕ Option ℤ :=
  label.elim (.inr none) (fun z => .inl (header + z))

def phaseTermStep (x : PhaseCapInput) (header : ℤ) (i : ℕ) : CommandTrace (ℤ ⊕ Option ℤ) :=
  if (placedTerm x.1 x.2 i).2.2.2 = 0 then pure (.inl header)
  else finishTerm header <$> phaseTermAt x i

/-- Run the accumulator initialization and the Phase terms in their original order. -/
def phaseTraceWithCap (x : PhaseCapInput) : CommandTrace (Option ℤ) := do
  emit (gateWord (.h x.1.2))
  CommandTrace.foldUntil (List.range x.1.1.terms.length) (phaseTermStep x) some 0

/-- Replay the complete Phase program on one branch in a contiguous block. -/
def placedPhaseTrace (x : PlacedPhaseInput) : CommandTrace (Option ℤ) :=
  phaseTraceWithCap (x, phaseTermCap x.1.J x.1.v)

private theorem placedTerm_polyTime :
    ComputableInPolyTime (fun p : PhaseCapInput × ℕ => placedTerm p.1.1 p.1.2 p.2)
      (encProd encPhaseCapInput encUnary) encPhaseTermContext := by
  have hx := fst encPhaseCapInput encUnary
  have hi := snd encPhaseCapInput encUnary
  have hc := hx.snd'
  have hfields := hx.fst'.fst'
  have hbase := hx.fst'.snd'
  have hb := hfields.fst'
  have ho := hfields.snd'.fst'
  have hw := hfields.snd'.snd'.fst'
  have hJ := hfields.snd'.snd'.snd'.fst'
  have hterms := hfields.snd'.snd'.snd'.snd'.snd'
  have hterm := listGetDWithInput hterms hi ([], 0)
  have hsize := rawTrialSize_binary.comp (hb.prod hw)
  have htermSize := binary_mul' (unary_to_binary.comp hc) hsize
  have hblock := binary_add' hbase (binary_add' (const 1)
    (binary_mul' (unary_to_binary.comp hi) htermSize))
  have h := (hb.prod (ho.prod (hw.prod (hblock.prod hterm.fst')))).prod
    (hJ.prod (hbase.prod hterm.snd'))
  exact h.of_enc_eq fun _ => rfl

private theorem phaseTermAt_polyTime :
    TracePolyTime (fun p : PhaseCapInput × ℕ => phaseTermAt p.1 p.2)
      (encProd encPhaseCapInput encUnary) encSignedOption := by
  have h := phaseTermTrace_polyTime.comp (placedTerm_polyTime.prod (fst encPhaseCapInput encUnary).snd')
  exact h.of_eq fun _ => rfl

theorem phaseTermAt_remaining (x : PhaseCapInput) (i : ℕ) : Remaining (phaseTermAt x i) :=
  phaseTermTrace_remaining _ _

private theorem finishTerm_polyTime :
    ComputableInPolyTime (fun p : ℤ × Option ℤ => finishTerm p.1 p.2)
      (encProd encIntBin encSignedOption) encTermState := by
  let e := encProd encIntBin encSignedOption
  have hadd := intBin_add' (fst e encIntBin).fst' (snd e encIntBin)
  have h := ComputableInPolyTime.optionElimWithInput
    (body := fun (x : ℤ × Option ℤ) z => (Sum.inl (x.1 + z) : ℤ ⊕ Option ℤ))
    (snd encIntBin encSignedOption) (const (Sum.inr none : ℤ ⊕ Option ℤ))
    ((sumInl encIntBin encSignedOption).comp hadd)
  exact h.of_enc_eq fun _ => rfl

private abbrev StepInput := (PhaseCapInput × ℤ) × ℕ
private abbrev encStepInput : StepInput ↪ List Bool := encProd (encProd encPhaseCapInput encIntBin) encUnary

private theorem phaseTermStep_polyTime :
    TracePolyTime (fun p : StepInput => phaseTermStep p.1.1 p.1.2 p.2)
      encStepInput encTermState := by
  have ha := fst (encProd encPhaseCapInput encIntBin) encUnary
  have hi := snd (encProd encPhaseCapInput encIntBin) encUnary
  have harg := ha.fst'.prod hi
  have hr := ha.snd'
  have hcoeff := (placedTerm_polyTime.comp harg).snd'.snd'.snd'
  have htest := hcoeff.decide_eq' (const 0)
  have ht := TracePolyTime.pure ((sumInl encIntBin encSignedOption).comp hr)
  have hterm := phaseTermAt_polyTime.comp harg
  have hz := snd encStepInput encSignedOption
  have hu := finishTerm_polyTime.comp ((hr.comp (fst encStepInput encSignedOption)).prod hz)
  refine (TracePolyTime.ite htest ht (hterm.bindContext (TracePolyTime.pure hu))).of_eq ?_
  intro x
  simp only [phaseTermStep, Function.comp_apply, decide_eq_true_eq, ← bind_pure_comp]
  rfl

/-- The code of the term update grows by at most the code of the new label. -/
private theorem finishTerm_size (header : ℤ) (out : Option ℤ) :
    (encTermState (finishTerm header out)).length ≤
      (encIntBin header).length + 1 + (encSignedOption out).length := by
  cases out with
  | none =>
    have h : (encTermState (finishTerm header none)).length = 1 := rfl
    rw [h]
    omega
  | some label =>
    have h := intCode_add_length header label
    simp only [finishTerm, Option.elim_some, encTermState, Cslib.Encoding.encSum_inl,
      encSignedOption, encSilentOption_some, List.length_cons]
    omega

private theorem phaseTermStep_size (x : PhaseCapInput) (header : ℤ) (i : ℕ) (history : List Bool)
    (size : ℕ) (he : (encCommandEvents (phaseTermAt x i history).1).length ≤ size)
    (hv : (encSignedOption (phaseTermAt x i history).2.1).length ≤ size) :
    let out := phaseTermStep x header i history
    (encCommandEvents out.1).length ≤ size ∧
      (encTermState out.2.1).length ≤ (encIntBin header).length + 1 + size ∧
      out.2.2.length ≤ history.length := by
  by_cases h : (placedTerm x.1 x.2 i).2.2.2 = 0
  · simp only [phaseTermStep, ite_eq_left h]
    exact ⟨Nat.zero_le _, Nat.le_add_right .., le_rfl⟩
  · simp only [phaseTermStep, ite_eq_right h]
    change (encCommandEvents ((phaseTermAt x i history).1 ++ [])).length ≤ size ∧
      (encTermState (finishTerm header (phaseTermAt x i history).2.1)).length ≤ _ ∧ _
    rw [List.append_nil]
    exact ⟨he, (finishTerm_size ..).trans (Nat.add_le_add_left hv _), phaseTermAt_remaining x i history⟩

theorem phaseTraceWithCap_polyTime : TracePolyTime phaseTraceWithCap encPhaseCapInput encSignedOption := by
  have hx := id' (encIn := encPhaseCapInput)
  have hfields := hx.fst'.fst'
  have hterms := hfields.snd'.snd'.snd'.snd'.snd'
  have hcount := (length_list (encProd encBits encRat)).comp hterms
  have hlist := range.comp hcount
  obtain ⟨size, hsize, hsize'⟩ :=
    TracePolyTime.exists_step_bound hx hlist phaseTermAt_polyTime
  have hrun := TracePolyTime.foldUntil (step := phaseTermStep) (finish := some)
    hx hlist (const 0 (encOut := encIntBin)) phaseTermStep_polyTime (optionSome encIntBin) hsize
    (fun x header i h hi hh =>
      let ⟨he, hv⟩ := hsize' x i h hi hh
      phaseTermStep_size x.1 header i h (size x) he hv)
  exact (TracePolyTime.emit (hWord_polyTime.comp hx.fst'.snd')).seq hrun

theorem placedPhaseTrace_polyTime :
    TracePolyTime placedPhaseTrace encPlacedPhaseInput encSignedOption := by
  have hx := id' (encIn := encPlacedPhaseInput)
  have hparams := hx.fst'.snd'.snd'.snd'
  have hcap := phaseTermCap_unary.comp (hparams.fst'.prod hparams.snd'.fst')
  exact phaseTraceWithCap_polyTime.comp (hx.prod hcap)

theorem placedPhaseTrace_remaining (x : PlacedPhaseInput) : Remaining (placedPhaseTrace x) := by
  unfold placedPhaseTrace phaseTraceWithCap
  refine (CommandTrace.remaining_emit _).bind (fun _ => Remaining.foldUntil ?_ _ _ _)
  intro header i
  exact Remaining.ite (CommandTrace.remaining_pure _) (Remaining.map (phaseTermAt_remaining _ _))


/-- Well-sized point-pair words present the two registers in order. -/
theorem rawPointPairWord_reads {width : ℕ} (pair : RawPointPair width) (i : Fin width) :
    pair.1 i = (rawPointPairWord pair)[i.val]?.getD false ∧
      pair.2 i = (rawPointPairWord pair)[width + i.val]?.getD false := by
  unfold rawPointPairWord
  have hi : i.val < (List.ofFn pair.1).length := by simp
  have hj : (List.ofFn pair.1).length ≤ width + i.val := by simp
  rw [List.getElem?_append_left hi, List.getElem?_append_right hj]
  simp [i.isLt]

abbrev PhaseRawTerms (width : ℕ) := List (RawPointPair width × ℚ)

def placedRawInput (b order width J v base : ℕ) (terms : PhaseRawTerms width) :
    PlacedPhaseInput :=
  (phaseFields (PhaseInput.ofRaw b order width J v terms), base)

private def phaseAttemptWires (b width J v count : ℕ) (i : Fin count) (j : Fin (phaseTermCap J v)) :
    Fin (rawTrialQubits b width) ↪ Fin (phaseQubits b width J v count) :=
  ((blockWires j).trans (blockWires i)).trans (Fin.natAddEmb 1)

private def phaseAttempt (b order width J v : ℕ) (terms : PhaseRawTerms width)
    (i : Fin terms.length) (j : Fin (phaseTermCap J v)) :
    Program b width (phaseQubits b width J v terms.length) (Option (ZMod order)) ×
      {wire : Fin (phaseQubits b width J v terms.length) //
        phaseAccumulator b width J v terms.length ≠ wire} :=
  let wires := phaseAttemptWires b width J v terms.length i j
  let target := wires (rawTrialWire b width)
  ((rawTrialProgram b order width (terms.get i).1).rewire wires, ⟨target, by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 1 + _ at hv
    omega⟩)

private def phaseTermProgram (b order width J v : ℕ) (terms : PhaseRawTerms width)
    (i : Fin terms.length)
    (later : ZMod order → Program b width (phaseQubits b width J v terms.length) (Option (ZMod order)))
    (header : ZMod order) :
    Program b width (phaseQubits b width J v terms.length) (Option (ZMod order)) :=
  if (terms.get i).2 = 0 then later header else do
    let result ← runPhaseTerm J (terms.get i).2 (phaseAccumulator b width J v terms.length)
      ((List.finRange (phaseTermCap J v)).map (phaseAttempt b order width J v terms i)) header 0
    match result with
    | none => pure none
    | some updated => later updated

private theorem phaseProgramRaw_terms (b order width J v : ℕ) (terms : PhaseRawTerms width) :
    phaseProgramRaw b order width J v terms =
      (Program.applyGate (.h (phaseAccumulator b width J v terms.length))
          (phaseAccumulator b width J v terms.length).isLt >>= fun _ =>
        ((List.finRange terms.length).foldr (phaseTermProgram b order width J v terms)
          (fun h => pure (some h))) 0) := by
  unfold phaseProgramRaw
  congr 1


private theorem placedTerm_forRaw (b order width J v base : ℕ) (terms : PhaseRawTerms width)
    (i : Fin terms.length) :
    placedTerm (placedRawInput b order width J v base terms) (phaseTermCap J v) i.val =
      ((b, order, width, base + (1 + i.val * (phaseTermCap J v * rawTrialQubits b width)),
        rawPointPairWord (terms.get i).1), J, base, (terms.get i).2) := by
  simp [placedTerm, placedRawInput, phaseFields, PhaseInput.ofRaw, PhaseFields.b, PhaseFields.order,
    PhaseFields.width, PhaseFields.J, PhaseFields.terms, List.getD]

private theorem phaseTermAt_branch (b order width J v base : ℕ) (terms : PhaseRawTerms width)
    (i : Fin terms.length) (header : ZMod order) :
    let w := fun k : Fin (phaseQubits b width J v terms.length) => base + k.val
    let ctx := placedRawInput b order width J v base terms
    ProgramTrace.branch w (runPhaseTerm J (terms.get i).2 (phaseAccumulator b width J v terms.length)
      ((List.finRange (phaseTermCap J v)).map (phaseAttempt b order width J v terms i)) header 0) =
      Option.map (fun z : ℤ => header + (z : ZMod order)) <$> phaseTermAt (ctx, phaseTermCap J v) i.val := by
  dsimp only
  let w := fun k : Fin (phaseQubits b width J v terms.length) => base + k.val
  let param := ((b, order, width, base + (1 + i.val * (phaseTermCap J v * rawTrialQubits b width)),
    rawPointPairWord (terms.get i).1), J, base, (terms.get i).2)
  have hw (j : Fin (phaseTermCap J v)) : w ∘ phaseAttemptWires b width J v terms.length i j =
      fun k => attemptTarget param j.val + k.val := by
    funext k
    change base + (1 + (finProdFinEquiv (i, finProdFinEquiv (j, k))).val) =
      (base + (1 + i.val * (phaseTermCap J v * rawTrialQubits b width))) +
        j.val * rawTrialQubits b width + k.val
    simp only [finProdFinEquiv_apply_val]
    ring
  have hsingle (j : Fin (phaseTermCap J v)) :
      ProgramTrace.branch w (phaseAttempt b order width J v terms i j).1 =
        Option.map (fun z : ℤ => (z : ZMod order)) <$> attemptTrialTrace param j.val ∧
      w (phaseAttempt b order width J v terms i j).2.val = attemptTarget param j.val := by
    constructor
    · have htrial := branch_rawTrial (b := b) (order := order) (attemptTarget param j.val)
        (terms.get i).1 (rawPointPairWord (terms.get i).1) (rawPointPairWord_reads (terms.get i).1)
      change ProgramTrace.branch w ((rawTrialProgram b order width (terms.get i).1).rewire
        (phaseAttemptWires b width J v terms.length i j)) = _
      rw [ProgramTrace.branch_rewire, hw]
      exact htrial
    · have he := congrFun (hw j) (rawTrialWire b width)
      exact he
  have hlist (slots : List (Fin (phaseTermCap J v))) :
      List.Forall₂ (fun p j =>
        ProgramTrace.branch w p.1 = Option.map (fun z : ℤ => (z : ZMod order)) <$> attemptTrialTrace param j ∧
          w p.2.val = attemptTarget param j)
        (slots.map (phaseAttempt b order width J v terms i)) (slots.map Fin.val) := by
    induction slots with
    | nil => exact List.Forall₂.nil
    | cons j slots ih => exact List.Forall₂.cons (hsingle j) ih
  have ht := branch_runPhaseTerm param w (phaseAccumulator b width J v terms.length) rfl _ _
    (hlist (List.finRange (phaseTermCap J v))) header 0
  rw [finRange_values] at ht
  unfold phaseTermAt
  rw [placedTerm_forRaw]
  simpa only [phaseTermTrace, addPhaseIncrement, sub_zero, Int.cast_zero] using ht

theorem branch_phaseProgramRaw (b order width J v base : ℕ) (terms : PhaseRawTerms width) :
    ProgramTrace.branch (fun i => base + i.val) (phaseProgramRaw b order width J v terms) =
      Option.map (fun z : ℤ => (z : ZMod order)) <$>
        placedPhaseTrace (placedRawInput b order width J v base terms) := by
  let w (i : Fin (phaseQubits b width J v terms.length)) := base + i.val
  let ctx := (placedRawInput b order width J v base terms, phaseTermCap J v)
  let castLabel := Option.map (fun z : ℤ => (z : ZMod order))
  have hterms (indices : List (Fin terms.length)) (header : ℤ) :
      ProgramTrace.branch w ((indices.foldr (phaseTermProgram b order width J v terms)
        (fun h => pure (some h))) (header : ZMod order)) =
      castLabel <$> CommandTrace.foldUntil (indices.map Fin.val) (phaseTermStep ctx) some header := by
    induction indices generalizing header with
    | nil => rfl
    | cons i is ih =>
      have hterm := phaseTermAt_branch b order width J v base terms i (header : ZMod order)
      have hcoeff : (placedTerm ctx.1 ctx.2 i.val).2.2.2 = (terms.get i).2 := by
        unfold ctx
        rw [placedTerm_forRaw]
      simp only [List.foldr_cons, List.map_cons, CommandTrace.foldUntil_cons, phaseTermProgram,
        phaseTermStep, hcoeff, map_bind]
      split
      · simp only [pure_bind, Sum.elim_inl]
        exact ih header
      · rw [ProgramTrace.branch_bind']
        erw [hterm]
        simp only [bind_map_left]
        congr 1
        funext out
        cases out with
        | none => rfl
        | some label =>
          simp only [finishTerm, Option.elim_some, Option.map_some, Sum.elim_inl, ← Int.cast_add]
          exact ih (header + label)
  rw [phaseProgramRaw_terms, ProgramTrace.branch_bind', branch_gate_h]
  unfold placedPhaseTrace phaseTraceWithCap
  simp only [map_bind]
  congr 1
  funext _
  have hn : ctx.1.1.terms.length = terms.length := List.length_map ..
  change ProgramTrace.branch w (((List.finRange terms.length).foldr
    (phaseTermProgram b order width J v terms) (fun h => pure (some h))) 0) =
      castLabel <$> CommandTrace.foldUntil (List.range ctx.1.1.terms.length) (phaseTermStep ctx) some 0
  rw [hn, ← finRange_values]
  simpa only [Int.cast_zero] using hterms (List.finRange terms.length) 0


end LevelledHE.Lib.GSetupAlt
end
