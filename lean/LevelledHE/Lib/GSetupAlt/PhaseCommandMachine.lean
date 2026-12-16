module

public import LevelledHE.Lib.GSetupAlt.PhaseProgramTrace
public import LevelledHE.Lib.GSetupAlt.PhaseBudget
import LevelledHE.Lib.EfficiencyAlt.ReadMachineSchedule
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G P2
open Cslib.Encoding (length_encProd)

abbrev encPhaseCommand : Option (List Bool) ↪ List Bool := Cslib.Encoding.encOption encBits

theorem explicitOption_polyTime {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime id (encSilentOption enc) (Cslib.Encoding.encOption enc) := by
  have hword := encodedWord (enc := encSilentOption enc)
  refine (ite' (bitsIsEmpty.comp hword) (const [false]) hword).of_enc_eq ?_
  intro v
  cases v <;> rfl

abbrev TraceQuery := List CommandEvent × List Bool × ℕ × ℕ
abbrev encTraceQuery : TraceQuery ↪ List Bool :=
  encProd encCommandEvents (encProd encBits (encProd encUnary encUnary))

theorem traceCommand_polyTime :
    ComputableInPolyTime (fun q : TraceQuery => ProgramTrace.traceCommand q.1 q.2.1 q.2.2.1 q.2.2.2)
      encTraceQuery encPhaseCommand := by
  have x := id' (encIn := encTraceQuery)
  have he := x.fst'
  have hout := x.snd'.fst'
  have hi := x.snd'.snd'.fst'
  have hh := x.snd'.snd'.snd'
  have hprefix := listTakeWithInput he hi
  have hbits := unary_sum.comp ((ComputableInPolyTime.map (snd encBits encUnary)).comp hprefix)
  have hvalid := hbits.decide_eq' hh
  have hlast := hi.decide_eq' ((length_list encCommandEvent).comp he)
  have hdone := (optionSome encBits).comp (outputWord_polyTime.comp hout)
  have hnext := ComputableInPolyTime.getElem? (encA := encCommandEvent) he hi
  have hv := (snd encTraceQuery encCommandEvent).fst'
  have hmap := hnext.optionMapWithInput (f := fun (_ : TraceQuery) (e : CommandEvent) => e.1) hv
  have h := (explicitOption_polyTime encBits).comp (ite' hvalid (ite' hlast hdone hmap) (const none))
  refine h.of_enc_eq ?_
  intro q
  simp only [ProgramTrace.traceCommand, Function.comp_apply, id_eq, decide_eq_true_eq]

def phaseLabelWord (order : ℕ) (label : Option ℤ) : List Bool :=
  Cslib.Encoding.encOption encNat (label.map fun z => phaseLabelValue z order)

theorem phaseLabelWord_eq (order : ℕ) (label : Option ℤ) :
    phaseLabelWord order label = Cslib.Encoding.encOption encNat
      ((label.map (fun z : ℤ => (z : ZMod order))).map ZMod.val) := by
  simp only [phaseLabelWord, Option.map_map, Function.comp_def, phaseLabelValue_eq]

theorem phaseLabelWord_polyTime :
    ComputableInPolyTime (fun p : ℕ × Option ℤ => phaseLabelWord p.1 p.2)
      (encProd encNat encSignedOption) encBits := by
  let encIn := encProd encNat encSignedOption
  have hx := (fst encIn encIntBin).fst'
  have hz := snd encIn encIntBin
  have hval := phaseLabelValue_polyTime.comp (hz.prod hx)
  have hopt := (snd encNat encSignedOption).optionMapWithInput
    (f := fun (x : ℕ × Option ℤ) (z : ℤ) => phaseLabelValue z x.1) hval
  have h := encodedWord.comp ((explicitOption_polyTime encNat).comp hopt)
  exact h.of_enc_eq fun _ => rfl

abbrev PhaseFieldsQuery := PhaseFields × ℕ × List Bool
abbrev encPhaseFieldsQuery : PhaseFieldsQuery ↪ List Bool :=
  encProd encPhaseFields (encProd encNat encBits)
abbrev encPhaseFieldsQueryUnary : PhaseFieldsQuery ↪ List Bool :=
  encProd encPhaseFieldsUnary (encProd encUnary encBits)

def phaseQueryKernel (x : PhaseFieldsQuery) : Option (List Bool) :=
  let trace := if phaseFieldsValid x.1 then placedPhaseTrace (x.1, 0) x.2.2
    else CommandTrace.pure none x.2.2
  ProgramTrace.traceCommand trace.1 (phaseLabelWord x.1.order trace.2.1) x.2.1 x.2.2.length

theorem phaseQueryKernel_polyTime :
    ComputableInPolyTime phaseQueryKernel encPhaseFieldsQueryUnary encPhaseCommand := by
  have x := id' (encIn := encPhaseFieldsQueryUnary)
  have hx := x.fst'
  have hargs := x.snd'
  have ho := hx.snd'.fst'
  have hi := hargs.fst'
  have hh := hargs.snd'
  have htest := phaseFieldsValid_polyTime.comp hx
  have htrace := placedPhaseTrace_polyTime.comp (hx.prod (const 0 (encOut := encNat)))
  have hdefault := TracePolyTime.pure
    (const (none : Option ℤ) (encOut := encSignedOption) (encIn := encPhaseFieldsQueryUnary))
  have hg := ComputableInPolyTime.comp (TracePolyTime.ite htest htrace hdefault) (x.prod hh)
  have hv := phaseLabelWord_polyTime.comp (ho.prod hg.snd'.fst')
  refine (traceCommand_polyTime.comp (hg.fst'.prod (hv.prod
    (hi.prod (length_bits.comp hh))))).of_enc_eq ?_
  intro q
  simp only [phaseQueryKernel, Function.comp_apply]
  by_cases h : phaseFieldsValid q.1 = true
  · simp only [h, ite_true]
  · simp only [ite_eq_right h]

private def readPair (width : ℕ) (word : List Bool) : RawPointPair width :=
  (fun i => word[i.val]?.getD false, fun i => word[width + i.val]?.getD false)

private theorem readPair_word (width : ℕ) (word : List Bool) (h : word.length = 2 * width) :
    rawPointPairWord (readPair width word) = word := by
  unfold rawPointPairWord
  apply List.ext_getElem (by simp [h, two_mul])
  intro j hj hw
  by_cases hleft : j < width
  · rw [List.getElem_append_left (by simpa using hleft), List.getElem_ofFn]
    simp [readPair, List.getElem?_eq_getElem hw]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hleft), List.getElem_ofFn]
    have hindex : width + (j - width) = j := Nat.add_sub_of_le (Nat.le_of_not_gt hleft)
    simp [readPair, hindex, List.getElem?_eq_getElem hw]

private theorem phaseInput_valid_raw (input : PhaseInput) (h : phaseFieldsValid (phaseFields input)) :
    input = PhaseInput.ofRaw input.b input.order input.width input.J input.v
      (input.terms.map fun t => (readPair input.width t.1, t.2)) := by
  have ht : ∀ e ∈ input.terms, e.1.length = 2 * input.width := by
    intro e he
    change input.terms.all (fun t => decide (t.1.length = 2 * input.width)) = true at h
    exact of_decide_eq_true ((List.all_eq_true.mp h) e he)
  have hl : (input.terms.map fun t => (rawPointPairWord (readPair input.width t.1), t.2)) = input.terms := by
    calc
      _ = input.terms.map id := List.map_congr_left (fun t ht' => by simp [readPair_word _ _ (ht t ht')])
      _ = _ := List.map_id _
  cases input
  simp only [PhaseInput.ofRaw, List.map_map, Function.comp_def]
  congr 1
  exact hl.symm

private theorem traceCommand_fromRaw (b order width J v : ℕ) (terms : PhaseRawTerms width)
    (step : ℕ) (history : List Bool) :
    phaseQueryKernel (phaseFields (PhaseInput.ofRaw b order width J v terms), step, history) =
      PhaseInput.command (PhaseInput.ofRaw b order width J v terms, step, history) := by
  let input := PhaseInput.ofRaw b order width J v terms
  have h : phaseFieldsValid (phaseFields input) = true := by
    simp [phaseFieldsValid, phaseFields, PhaseFields.terms, PhaseFields.width, input, PhaseInput.ofRaw,
      rawPointPairWord, two_mul, List.all_eq_true]
  have hb := branch_phaseProgramRaw b order width J v 0 terms
  change ProgramTrace.branch (fun i => (0 : ℕ) + i.val) (phaseProgramRaw b order width J v terms) =
    Option.map (fun z : ℤ => (z : ZMod order)) <$> placedPhaseTrace (phaseFields input, 0) at hb
  simp only [Nat.zero_add] at hb
  change phaseQueryKernel (phaseFields input, step, history) = PhaseInput.command (input, step, history)
  change phaseQueryKernel (phaseFields input, step, history) =
    input.procedure.program.command (fun z => Cslib.Encoding.encOption encNat (z.map ZMod.val)) step history
  rw [phaseInput_ofRaw_procedure b order width J v terms]
  change _ = (phaseProgramRaw b order width J v terms).command
    (fun z => Cslib.Encoding.encOption encNat (z.map ZMod.val)) step history
  rw [← ProgramTrace.traceCommand_eq, hb]
  simp only [phaseQueryKernel, h, ite_true, phaseLabelWord_eq, Functor.map, CommandTrace.bind,
    Function.comp_apply, CommandTrace.pure, List.append_nil]
  rfl

theorem phaseQueryKernel_eq (input : PhaseInput) (step : ℕ) (history : List Bool) :
    phaseQueryKernel (phaseFields input, step, history) = PhaseInput.command (input, step, history) := by
  by_cases h : phaseFieldsValid (phaseFields input) = true
  · obtain hi := phaseInput_valid_raw input h
    conv_lhs => rw [hi]
    conv_rhs => rw [hi]
    exact traceCommand_fromRaw ..
  · have hp := parsePhaseTerms_properties input.width input.terms
    cases he : input.terms.mapM (parsePhaseTerm input.width) with
    | some terms =>
      rw [he] at hp
      exact False.elim (h hp.1)
    | none =>
      change phaseQueryKernel (phaseFields input, step, history) =
        (match input.terms.mapM (parsePhaseTerm input.width) with
          | none => (⟨0, .done none⟩ : Procedure input.b input.width (Option (ZMod input.order)))
          | some terms => ⟨_, phaseProgramRaw input.b input.order input.width input.J input.v terms⟩).program.command
            (fun z : Option (ZMod input.order) => Cslib.Encoding.encOption encNat (z.map ZMod.val)) step history
      rw [he, ← ProgramTrace.traceCommand_eq]
      simp only [phaseQueryKernel, ite_eq_right h, phaseLabelWord_eq]
      rfl

def phaseQueryBudget (q : PhaseFieldsQuery) : ℕ :=
  phaseFieldsBudget q.1 + q.2.1

theorem phaseQueryBudget_binary :
    ComputableInPolyTime phaseQueryBudget encPhaseFieldsQuery encNat :=
  binary_add' (phaseFieldsBudget_binary.comp (fst encPhaseFields (encProd encNat encBits)))
    ((snd encPhaseFields (encProd encNat encBits)).fst')

def clampPhaseQuery (q : PhaseFieldsQuery × ℕ) : PhaseFieldsQuery :=
  (clampPhaseFields (q.1.1, q.2), min q.1.2.1 q.2, q.1.2.2)

theorem clampPhaseQuery_polyTime :
    ComputableInPolyTime clampPhaseQuery (encProd encPhaseFieldsQuery encUnary) encPhaseFieldsQueryUnary := by
  have hx := fst encPhaseFieldsQuery encUnary
  have hb := snd encPhaseFieldsQuery encUnary
  have hf := clampPhaseFields_polyTime.comp (hx.fst'.prod hb)
  exact hf.prod ((unary_min_bounded hx.snd'.fst' hb).prod hx.snd'.snd')

theorem clampPhaseQuery_eq (q : PhaseFieldsQuery) :
    clampPhaseQuery (q, phaseQueryBudget q) = q := by
  have h : phaseFieldsBudget q.1 ≤ phaseQueryBudget q := Nat.le_add_right ..
  have h' : q.2.1 ≤ phaseQueryBudget q := Nat.le_add_left ..
  simp only [clampPhaseQuery, clampPhaseFields_of_le q.1 _ h, min_eq_left h']

abbrev PhaseQuery := PhaseInput × ℕ × List Bool
abbrev encPhaseQuery : PhaseQuery ↪ List Bool := encProd PhaseInput.enc (encProd encNat encBits)

def phaseQueryFields (q : PhaseQuery) : PhaseFieldsQuery := (phaseFields q.1, q.2)

def phaseQueryTime (c d : ℕ) (q : PhaseQuery) : ℕ :=
  let budget := phaseQueryBudget (phaseQueryFields q)
  c * (budget + 1) * (3 * ((encPhaseQuery q).length + budget + 1) + 1) ^ d

def phaseQuerySpace (c d : ℕ) (q : PhaseQuery) : ℕ :=
  let budget := phaseQueryBudget (phaseQueryFields q)
  c * (3 * ((encPhaseQuery q).length + budget + 1) + 1) ^ d

/-- Compile the indexed Phase controller on all typed queries. -/
theorem phaseCommand_computable : ∃ c d : ℕ,
    ComputableInTimeAndSpace PhaseInput.command encPhaseQuery encPhaseCommand
      (phaseQueryTime c d) (phaseQuerySpace c d) := by
  obtain ⟨c, d, k, State, finiteState, tm, htm⟩ :=
    Lib.EfficiencyAlt.timeAndSpace_with_unary_budget phaseQueryBudget_binary
      (phaseQueryKernel_polyTime.comp clampPhaseQuery_polyTime) none
  refine ⟨c, d, k, State, finiteState, tm, ?_⟩
  rintro ⟨input, step, history⟩
  have h := htm (phaseFields input, step, history)
  have he : encPhaseFieldsQuery (phaseFields input, step, history) =
      encPhaseQuery (input, step, history) := rfl
  change tm.ComputesInTimeAndSpace
    (encPhaseFieldsQuery (phaseFields input, step, history))
    (encPhaseCommand (PhaseInput.command (input, step, history))) _ _
  simpa only [Function.comp_apply, clampPhaseQuery_eq, phaseQueryKernel_eq,
    phaseQueryTime, phaseQuerySpace, phaseQueryFields, ← he] using h


/-- The indexed controller's clock is polynomial on valid raw queries. -/
theorem phaseCommand_timed (F : G.ActionFamily) : PhaseCommandTimed F := by
  obtain ⟨c, d, h⟩ := phaseCommand_computable
  obtain ⟨R, hR⟩ := phaseResources_polynomial F
  refine ⟨Polynomial.C c * (2 * R + 1) * (3 * (6 * R + 3) + 1) ^ d,
    phaseQueryTime c d, phaseQuerySpace c d, h, ?_⟩
  intro b D J v terms hD hterms _ input steps step history hs hh
  obtain ⟨hlen, _, hsteps, _⟩ := hR b D J v terms hD hterms
  let bound := R.eval input.workParameter
  have hl : input.enc.length + phaseFieldsBudget (phaseFields input) ≤ bound := hlen
  have hstep : step ≤ bound := hs.trans hsteps
  have hbit := length_encNat_le_self step
  have hbudget : phaseQueryBudget (phaseQueryFields (input, step, history)) ≤ 2 * bound := by
    change phaseFieldsBudget (phaseFields input) + step ≤ _
    omega
  have hsize : (encPhaseQuery (input, step, history)).length +
      phaseQueryBudget (phaseQueryFields (input, step, history)) ≤ 6 * bound + 2 := by
    simp only [encPhaseQuery, length_encProd, encBits_apply, phaseQueryFields, phaseQueryBudget]
    omega
  change phaseQueryTime c d (input, step, history) ≤ _
  simp only [phaseQueryTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_pow]
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul_left _ (Nat.succ_le_succ hbudget)
  · apply Nat.pow_le_pow_left
    change 3 * ((encPhaseQuery (input, step, history)).length +
      phaseQueryBudget (phaseQueryFields (input, step, history)) + 1) + 1 ≤ 3 * (6 * bound + 3) + 1
    omega

/-- The Phase controller, registers, and coherent calls meet the frozen work bound. -/
theorem phase_workBound (F : G.ActionFamily) : PhaseWorkBound F :=
  phaseWorkBound_of_command F (phaseCommand_timed F)

end LevelledHE.Lib.GSetupAlt
end
