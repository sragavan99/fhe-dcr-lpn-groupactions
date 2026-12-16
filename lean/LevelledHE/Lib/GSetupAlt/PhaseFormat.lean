module

public import LevelledHE.Defs.G.TransitionCost
import LevelledHE.Lib.GClosed.Keys
import LevelledHE.Lib.EfficiencyAlt.ReadMachineSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G P2

abbrev PhaseFields := ℕ × ℕ × ℕ × ℕ × ℕ × List (List Bool × ℚ)
abbrev PhaseFields.b (x : PhaseFields) : ℕ := x.1
abbrev PhaseFields.order (x : PhaseFields) : ℕ := x.2.1
abbrev PhaseFields.width (x : PhaseFields) : ℕ := x.2.2.1
abbrev PhaseFields.J (x : PhaseFields) : ℕ := x.2.2.2.1
abbrev PhaseFields.v (x : PhaseFields) : ℕ := x.2.2.2.2.1
abbrev PhaseFields.terms (x : PhaseFields) : List (List Bool × ℚ) := x.2.2.2.2.2

abbrev encPhaseTerms := encList (encProd encBits encRat)

abbrev encPhaseFields : PhaseFields ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat (encProd encNat (encProd encNat encPhaseTerms))))

abbrev encPhaseFieldsUnary : PhaseFields ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd encUnary
    (encProd encUnary (encProd encUnary encPhaseTerms))))

def phaseFields (input : PhaseInput) : PhaseFields :=
  (input.b, input.order, input.width, input.J, input.v, input.terms)

def phaseFieldsBudget (x : PhaseFields) : ℕ := x.b + x.width + x.J + x.v

def clampPhaseFields (x : PhaseFields × ℕ) : PhaseFields :=
  (min x.1.b x.2, x.1.order, min x.1.width x.2, min x.1.J x.2, min x.1.v x.2, x.1.terms)

theorem clampPhaseFields_of_le (x : PhaseFields) (bound : ℕ) (h : phaseFieldsBudget x ≤ bound) :
    clampPhaseFields (x, bound) = x := by
  rcases x with ⟨b, order, width, J, v, terms⟩
  change b + width + J + v ≤ bound at h
  have hb : b ≤ bound := by omega
  have hw : width ≤ bound := by omega
  have hJ : J ≤ bound := by omega
  have hv : v ≤ bound := by omega
  simp only [clampPhaseFields, PhaseFields.b, PhaseFields.width, PhaseFields.J, PhaseFields.v,
    PhaseFields.order, PhaseFields.terms, min_eq_left hb, min_eq_left hw, min_eq_left hJ, min_eq_left hv]

theorem clampPhaseFields_eq (x : PhaseFields) :
    clampPhaseFields (x, phaseFieldsBudget x) = x :=
  clampPhaseFields_of_le x _ le_rfl

theorem phaseFieldsBudget_binary :
    ComputableInPolyTime phaseFieldsBudget encPhaseFields encNat := by
  have hx := id' (encIn := encPhaseFields)
  exact binary_add' (binary_add' (binary_add' hx.fst' hx.snd'.snd'.fst')
    hx.snd'.snd'.snd'.fst') hx.snd'.snd'.snd'.snd'.fst'

theorem unary_min_bounded {α : Type} {input : α ↪ List Bool} {value bound : α → ℕ}
    (hv : ComputableInPolyTime value input encNat)
    (hb : ComputableInPolyTime bound input encUnary) :
    ComputableInPolyTime (fun x => min (value x) (bound x)) input encUnary := by
  have hb' := unary_to_binary.comp hb
  have h := ite' (binary_le' hv hb') hv hb'
  have hm : ComputableInPolyTime (fun x => min (value x) (bound x)) input encNat := by
    refine h.of_enc_eq fun x => congrArg encNat ?_
    by_cases hle : value x ≤ bound x
    · simp [hle]
    · simp [hle, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hle))]
  exact binary_to_unary_bounded hm hb (fun _ => min_le_right _ _)

theorem clampPhaseFields_polyTime :
    ComputableInPolyTime clampPhaseFields (encProd encPhaseFields encUnary) encPhaseFieldsUnary := by
  have hx := fst encPhaseFields encUnary
  have hcap := snd encPhaseFields encUnary
  exact (unary_min_bounded hx.fst' hcap).prod (hx.snd'.fst'.prod
    ((unary_min_bounded hx.snd'.snd'.fst' hcap).prod
      ((unary_min_bounded hx.snd'.snd'.snd'.fst' hcap).prod
        ((unary_min_bounded hx.snd'.snd'.snd'.snd'.fst' hcap).prod hx.snd'.snd'.snd'.snd'.snd'))))

theorem encPhaseFields_eq (input : PhaseInput) : encPhaseFields (phaseFields input) = input.enc :=
  rfl

def parsePhaseTerm (width : ℕ) (term : List Bool × ℚ) : Option (RawPointPair width × ℚ) :=
  (fun pair => (pair, term.2)) <$> decodePointPair width term.1

private theorem phaseTerms_fromRaw (width : ℕ) (terms : List (RawPointPair width × ℚ)) :
    (terms.map fun term => (rawPointPairWord term.1, term.2)).mapM (parsePhaseTerm width) =
      some terms := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    rw [List.map_cons, List.mapM_cons]
    change (parsePhaseTerm width (rawPointPairWord term.1, term.2)).bind
      (fun x => ((terms.map fun t => (rawPointPairWord t.1, t.2)).mapM
        (parsePhaseTerm width)).bind (fun xs => some (x :: xs))) = some (term :: terms)
    rw [ih]
    simp [parsePhaseTerm, GClosed.decode_rawPointPairWord, Option.bind]

theorem phaseInput_ofRaw_procedure (b order width J v : ℕ) (terms : List (RawPointPair width × ℚ)) :
    (PhaseInput.ofRaw b order width J v terms).procedure =
      ⟨phaseQubits b width J v terms.length, phaseProgramRaw b order width J v terms⟩ := by
  unfold PhaseInput.procedure PhaseInput.ofRaw
  dsimp only
  have he : (fun (term : List Bool × ℚ) =>
      match term with | (word, co) => (fun pair => (pair, co)) <$> decodePointPair width word) =
      parsePhaseTerm width := by
    funext term
    cases term
    rfl
  have hm : (fun (term : RawPointPair width × ℚ) =>
      match term with | (pair, co) => (rawPointPairWord pair, co)) =
      (fun term => (rawPointPairWord term.1, term.2)) := by
    funext term
    cases term
    rfl
  rw [he, hm, phaseTerms_fromRaw]

theorem parsePhaseTerms_properties (width : ℕ) (terms : List (List Bool × ℚ)) :
    match terms.mapM (parsePhaseTerm width) with
    | none => terms.all (fun term => decide (term.1.length = 2 * width)) = false
    | some out => terms.all (fun term => decide (term.1.length = 2 * width)) = true ∧
        out.length = terms.length := by
  induction terms with
  | nil => exact ⟨rfl, rfl⟩
  | cons term terms ih =>
    rw [List.mapM_cons]
    change (match (parsePhaseTerm width term).bind
      (fun x => (terms.mapM (parsePhaseTerm width)).bind (fun xs => some (x :: xs))) with
      | none => _
      | some out => _) 
    by_cases h : term.1.length = 2 * width
    · have hp : parsePhaseTerm width term = some
        ((fun i => term.1[i.val]?.getD false, fun i => term.1[width + i.val]?.getD false), term.2) := by
        simp [parsePhaseTerm, decodePointPair, h]
      rw [hp]
      cases ho : terms.mapM (parsePhaseTerm width) with
      | none => simpa only [ho, Option.bind, List.all_cons, h, decide_true,
          Bool.true_and] using ih
      | some out =>
        rw [ho] at ih
        simp only [Option.bind, List.all_cons, h, decide_true, Bool.true_and,
          List.length_cons, ih.1, ih.2, and_self]
    · have hp : parsePhaseTerm width term = none := by simp [parsePhaseTerm, decodePointPair, h]
      simp only [hp, Option.bind, List.all_cons, h, decide_false, Bool.false_and]
def phaseFieldsValid (x : PhaseFields) : Bool :=
  x.terms.all (fun term => decide (term.1.length = 2 * x.width))

theorem phaseFieldsValid_polyTime :
    ComputableInPolyTime phaseFieldsValid encPhaseFieldsUnary encBool := by
  have hx := id' (encIn := encPhaseFieldsUnary)
  have hw := hx.snd'.snd'.fst'
  have hs := hx.snd'.snd'.snd'.snd'.snd'
  have htestWidth := fst encUnary (encProd encBits encRat)
  have hword := (snd encUnary (encProd encBits encRat)).fst'
  have htest := (length_bits.comp hword).decide_eq' (unary_mul' (const 2) htestWidth)
  exact allWith htest hw hs

def phaseFieldsQubits (x : PhaseFields) : ℕ :=
  if phaseFieldsValid x then
    phaseQubits x.b x.width x.J x.v x.terms.length
  else 0

theorem phaseFieldsQubits_eq (input : PhaseInput) :
    phaseFieldsQubits (phaseFields input) = input.procedure.qubits := by
  have h := parsePhaseTerms_properties input.width input.terms
  change (if input.terms.all (fun term => decide (term.1.length = 2 * input.width)) then
      phaseQubits input.b input.width input.J input.v input.terms.length else 0) =
    (match input.terms.mapM (parsePhaseTerm input.width) with
      | none => (⟨0, .done none⟩ : P2.Procedure input.b input.width (Option (ZMod input.order)))
      | some out => ⟨_, phaseProgramRaw input.b input.order input.width input.J input.v out⟩).qubits
  cases ho : input.terms.mapM (parsePhaseTerm input.width) with
  | none =>
    rw [ho] at h
    simp only [h, Bool.false_eq_true, ite_false]
  | some out =>
    rw [ho] at h
    simp only [h.1, h.2, ite_true]

theorem phaseFieldsQubits_polyTime :
    ComputableInPolyTime phaseFieldsQubits encPhaseFieldsUnary encUnary := by
  have hx := id' (encIn := encPhaseFieldsUnary)
  have hb := hx.fst'
  have hw := hx.snd'.snd'.fst'
  have hJ := hx.snd'.snd'.snd'.fst'
  have hv := hx.snd'.snd'.snd'.snd'.fst'
  have hs := hx.snd'.snd'.snd'.snd'.snd'
  have hcount := (length_list (encProd encBits encRat)).comp hs
  have hattempt := unary_add' (unary_add' hb (const 1)) (unary_add' hb (const 1))
  have hcore := unary_add' (const 1) (unary_add' (unary_add' hb hw) hw)
  have htests := unary_add' (unary_add' (const 1) hb) (unary_add' (unary_mul' (const 4) hb) (const 8))
  have htrial := unary_add' hcore (unary_add' (unary_mul' ((unary_pow 2).comp hb) hattempt) htests)
  have hcap := unary_mul' (unary_mul' (const (2 ^ 21)) hJ)
    (unary_add' ((unary_pow 2).comp hv) (const 1))
  have hqubits := unary_add' (const 1) (unary_mul' hcount (unary_mul' hcap htrial))
  exact (ite' phaseFieldsValid_polyTime hqubits (const 0)).of_enc_eq fun x => congrArg encUnary (by
    simp only [phaseFieldsQubits, phaseQubits, rawTrialQubits, trialTestQubits, actorAttemptQubits,
      phaseRunQubits, phaseTermCap, Function.comp_apply])

/-- The Phase builder checks the point widths and writes the specified register count. -/
theorem phaseBuilder_computable :
    ∃ c d : ℕ,
      ComputableInTimeAndSpace (fun input : PhaseInput => input.procedure.qubits)
        PhaseInput.enc encUnary
        (fun input => c * (phaseFieldsBudget (phaseFields input) + 1) *
          (3 * ((PhaseInput.enc input).length + phaseFieldsBudget (phaseFields input) + 1) + 1) ^ d)
        (fun input => c * (3 * ((PhaseInput.enc input).length +
          phaseFieldsBudget (phaseFields input) + 1) + 1) ^ d) := by
  have hkernel := phaseFieldsQubits_polyTime.comp clampPhaseFields_polyTime
  obtain ⟨c, d, k, State, hfinite, tm, htm⟩ :=
    Lib.EfficiencyAlt.timeAndSpace_with_unary_budget phaseFieldsBudget_binary hkernel 0
  exact ⟨c, d, k, State, hfinite, tm, fun input => by
    have h := htm (phaseFields input)
    have hout := phaseFieldsQubits_eq input
    simpa only [Function.comp_apply, clampPhaseFields_eq, hout, encPhaseFields_eq] using h⟩

end LevelledHE.Lib.GSetupAlt
end
