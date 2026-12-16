module

public import LevelledHE.Lib.GSetupAlt.PhaseTrialTrace
public import LevelledHE.Lib.GSetupAlt.PhaseTraceUntil
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G P2
open CommandTrace (emit gateWord Remaining)

abbrev PhaseTermContext := TrialTraceInput × ℕ × ℕ × ℚ
abbrev encPhaseTermContext : PhaseTermContext ↪ List Bool :=
  encProd encTrialTraceInput (encProd encUnary (encProd encNat encRat))

abbrev TermCountInput := PhaseTermContext × ℕ
abbrev encTermCountInput : TermCountInput ↪ List Bool :=
  encProd encPhaseTermContext encUnary

abbrev encSignedOption : Option ℤ ↪ List Bool := encOption encIntBin
abbrev encTermState : ℤ ⊕ Option ℤ ↪ List Bool := encSum encIntBin encSignedOption

def attemptTarget (x : PhaseTermContext) (i : ℕ) : ℕ :=
  x.1.2.2.2.1 + i * rawTrialQubits x.1.1 x.1.2.2.1

def attemptTrialTrace (x : PhaseTermContext) (i : ℕ) : CommandTrace (Option ℤ) :=
  rawTrialTrace x.1.1 x.1.2.1 x.1.2.2.1 (attemptTarget x i) x.1.2.2.2.2

def fusionTrace (control target : ℕ) : CommandTrace Bool := do
  emit (gateWord (.cnot control target))
  CommandTrace.read (CommandTrace.measureWord target)

theorem fusionTrace_remaining (control target : ℕ) : Remaining (fusionTrace control target) :=
  (CommandTrace.remaining_emit _).bind (fun _ => CommandTrace.remaining_read _)

theorem fusionTrace_polyTime :
    TracePolyTime (fun x : ℕ × ℕ => fusionTrace x.1 x.2) encNatPair encBool :=
  (TracePolyTime.emit cnotWord_polyTime).seq
    (TracePolyTime.read (measureWord_polyTime.comp (snd encNat encNat)))

theorem branch_fusionTrace {b width n : ℕ} (w : Fin n → ℕ) (i j : Fin n) (h : i ≠ j) :
    ProgramTrace.branch (b := b) (width := width) w (fusionStep i j h) =
      fusionTrace (w i) (w j) :=
  branch_fusionStep w i j h

def attemptFusionTrace (x : PhaseTermContext) (i : ℕ) : CommandTrace Bool :=
  fusionTrace x.2.2.1 (attemptTarget x i)

private theorem attemptTarget_binary :
    ComputableInPolyTime (fun p : PhaseTermContext × ℕ => attemptTarget p.1 p.2)
      (encProd encPhaseTermContext encUnary) encNat := by
  have x := fst encPhaseTermContext encUnary
  have hi := unary_to_binary.comp (snd encPhaseTermContext encUnary)
  have hn := rawTrialSize_binary.comp (x.fst'.fst'.prod x.fst'.snd'.snd'.fst')
  exact binary_add' x.fst'.snd'.snd'.snd'.fst' (binary_mul' hi hn)

private theorem attemptTrialTrace_polyTime :
    TracePolyTime (fun p : PhaseTermContext × ℕ => attemptTrialTrace p.1 p.2)
      (encProd encPhaseTermContext encUnary) encSignedOption := by
  have x := (fst encPhaseTermContext encUnary).fst'
  have h := rawTrialTrace_polyTime.comp (x.fst'.prod (x.snd'.fst'.prod
    (x.snd'.snd'.fst'.prod (attemptTarget_binary.prod x.snd'.snd'.snd'.snd'))))
  exact h.of_eq fun _ => rfl

private theorem attemptFusionTrace_polyTime :
    TracePolyTime (fun p : PhaseTermContext × ℕ => attemptFusionTrace p.1 p.2)
      (encProd encPhaseTermContext encUnary) encBool := by
  have x := fst encPhaseTermContext encUnary
  have h := fusionTrace_polyTime.comp (x.snd'.snd'.fst'.prod attemptTarget_binary)
  exact h.of_eq fun _ => rfl

def afterFusion (running label : ℤ) (negative : Bool) : ℤ ⊕ Option ℤ :=
  let updated := running + fusionSign negative label
  if negative then .inl updated else .inr (some updated)

def acceptedAttempt (x : PhaseTermContext) (running : ℤ) (i : ℕ) (label : ℤ) :
    CommandTrace (ℤ ⊕ Option ℤ) :=
  if phaseFilter (order := x.1.2.1) x.2.1 (↑(running + label : ℤ)) x.2.2.2 then
    afterFusion running label <$> attemptFusionTrace x i
  else pure (.inl running)

def termAttemptTrace (x : PhaseTermContext) (running : ℤ) (i : ℕ) :
    CommandTrace (ℤ ⊕ Option ℤ) := do
  let estimate ← attemptTrialTrace x i
  estimate.elim (pure (.inr none)) (acceptedAttempt x running i)

theorem termAttemptTrace_remaining (x : PhaseTermContext) (running : ℤ) (i : ℕ) :
    Remaining (termAttemptTrace x running i) := by
  unfold termAttemptTrace
  refine (rawTrialTrace_remaining x.1.1 x.1.2.1 x.1.2.2.1
    (attemptTarget x i) x.1.2.2.2.2).bind ?_
  intro est
  cases est with
  | none => exact CommandTrace.remaining_pure _
  | some label =>
    exact Remaining.ite (Remaining.map (fusionTrace_remaining x.2.2.1 (attemptTarget x i)))
      (CommandTrace.remaining_pure _)

private theorem afterFusion_polyTime :
    ComputableInPolyTime (fun x : (ℤ × ℤ) × Bool => afterFusion x.1.1 x.1.2 x.2)
      (encProd (encProd encIntBin encIntBin) encBool) encTermState := by
  have hx := fst (encProd encIntBin encIntBin) encBool
  have hz := snd (encProd encIntBin encIntBin) encBool
  have hchange := ite' hz (intBin_neg.comp hx.snd') hx.snd'
  have hu := intBin_add' hx.fst' hchange
  exact ite' hz ((sumInl encIntBin encSignedOption).comp hu)
    ((sumInr encIntBin encSignedOption).comp ((optionSome encIntBin).comp hu))

private abbrev AttemptInput := (PhaseTermContext × ℤ) × ℕ
private abbrev encAttemptInput : AttemptInput ↪ List Bool :=
  encProd (encProd encPhaseTermContext encIntBin) encUnary

private theorem acceptedAttempt_polyTime :
    TracePolyTime (fun p : AttemptInput × ℤ => acceptedAttempt p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd encAttemptInput encIntBin) encTermState := by
  let ei := encProd encAttemptInput encIntBin
  have hx := fst encAttemptInput encIntBin
  have hterm := hx.fst'.fst'
  have hi := hx.snd'
  have hrun := hx.fst'.snd'
  have hz := snd encAttemptInput encIntBin
  have hbranch := phaseFilter_polyTime.comp
    (hterm.snd'.fst'.prod
      (hterm.fst'.snd'.fst'.prod ((intBin_add' hrun hz).prod hterm.snd'.snd'.snd')))
  have hfuse := attemptFusionTrace_polyTime.comp (hterm.prod hi)
  have hp := fst ei encBool
  have hb := snd ei encBool
  have hf := afterFusion_polyTime.comp (((hrun.comp hp).prod (hz.comp hp)).prod hb)
  have hyes := hfuse.bindContext (TracePolyTime.pure hf)
  have hno := TracePolyTime.pure ((sumInl encIntBin encSignedOption).comp hrun)
  exact (TracePolyTime.ite hbranch hyes hno).of_eq fun _ => rfl

private theorem termAttemptTrace_polyTime :
    TracePolyTime (fun p : AttemptInput => termAttemptTrace p.1.1 p.1.2 p.2)
      encAttemptInput encTermState := by
  have hx := id' (encIn := encAttemptInput)
  have htrial := attemptTrialTrace_polyTime.comp (hx.fst'.fst'.prod hx.snd')
  let ei := encProd encAttemptInput encSignedOption
  have hnone : TracePolyTime (fun _ : AttemptInput × Option ℤ => CommandTrace.pure (Sum.inr none : ℤ ⊕ Option ℤ))
      ei encTermState := TracePolyTime.pure (const (Sum.inr none : ℤ ⊕ Option ℤ))
  have hsome := acceptedAttempt_polyTime.comp
    ((fst ei encIntBin).fst'.prod (snd ei encIntBin))
  have h := TracePolyTime.optionElim (snd encAttemptInput encSignedOption) hnone hsome
  exact (htrial.bindContext h).of_eq fun _ => rfl

theorem intCode_add_length (x y : ℤ) :
    (encIntBin (x + y)).length ≤ (encIntBin x).length + (encIntBin y).length := by
  have h := Int.size_natAbs_add_le x y
  simp only [length_encIntBin]
  omega

theorem fusionSign_code_length (z : Bool) (label : ℤ) :
    (encIntBin (fusionSign z label)).length = (encIntBin label).length := by
  cases z <;> simp [fusionSign]

/-- Run a term within its prescribed attempt budget, returning the total fusion increment. -/
def phaseTermTrace (x : PhaseTermContext) (cap : ℕ) : CommandTrace (Option ℤ) :=
  CommandTrace.foldUntil (List.range cap) (termAttemptTrace x) (fun _ => none) 0

theorem phaseTermTrace_remaining (x : PhaseTermContext) (cap : ℕ) :
    Remaining (phaseTermTrace x cap) :=
  Remaining.foldUntil (termAttemptTrace_remaining x) _ _ _

private theorem termAttempt_growth (x : PhaseTermContext) (running : ℤ) (i : ℕ) (h : List Bool)
    (trialBound fusionBound : ℕ)
    (htrial : (encCommandEvents (attemptTrialTrace x i h).1).length ≤ trialBound)
    (hlabel : (encSignedOption (attemptTrialTrace x i h).2.1).length ≤ trialBound)
    (hfuse : (encCommandEvents (attemptFusionTrace x i (attemptTrialTrace x i h).2.2).1).length ≤ fusionBound) :
    let out := termAttemptTrace x running i h
    (encCommandEvents out.1).length ≤ trialBound + fusionBound + 2 ∧
      (encTermState out.2.1).length ≤ (encIntBin running).length + 1 + (trialBound + fusionBound + 2) ∧
      out.2.2.length ≤ h.length := by
  have hr := termAttemptTrace_remaining x running i h
  rcases he : attemptTrialTrace x i h with ⟨events, label, rest⟩
  rw [he] at htrial hlabel hfuse
  change (encCommandEvents events).length ≤ trialBound at htrial
  change (encSignedOption label).length ≤ trialBound at hlabel
  change (encCommandEvents (attemptFusionTrace x i rest).1).length ≤ fusionBound at hfuse
  refine and_assoc.mp ⟨?_, hr⟩
  simp only [termAttemptTrace, Bind.bind, CommandTrace.bind, he]
  cases label with
  | none =>
    change (encCommandEvents (events ++ [])).length ≤ _ ∧
      (encTermState (Sum.inr none)).length ≤ _
    rw [List.append_nil]
    have hs : (encTermState (Sum.inr none)).length = 1 := rfl
    rw [hs]
    omega
  | some z =>
    simp only [Option.elim, acceptedAttempt]
    split
    · rcases hm : attemptFusionTrace x i rest with ⟨more, negative, suffix⟩
      simp only [hm] at hfuse
      have hv : (encIntBin z).length ≤ trialBound := by
        simp only [encSignedOption, encSilentOption_some, List.length_cons] at hlabel
        omega
      simp only [Functor.map, CommandTrace.bind, hm]
      change (encCommandEvents (events ++ (more ++ []))).length ≤ _ ∧
        (encTermState (afterFusion running z negative)).length ≤ _
      rw [List.append_nil, Cslib.Encoding.encList_append, List.length_append]
      refine ⟨?_, ?_⟩
      · change (encCommandEvents events).length + (encCommandEvents more).length ≤ _
        omega
      have hs := intCode_add_length running (fusionSign negative z)
      rw [fusionSign_code_length] at hs
      cases negative <;>
        simp only [afterFusion, ite_true, Bool.false_eq_true, ite_false, encTermState, encSignedOption,
          Cslib.Encoding.encSum_inl, Cslib.Encoding.encSum_inr, encSilentOption_some,
          List.length_cons] <;> omega
    · change (encCommandEvents (events ++ [])).length ≤ _ ∧
        (encTermState (Sum.inl running)).length ≤ _
      simp only [List.append_nil, encTermState, Cslib.Encoding.encSum_inl, List.length_cons]
      omega


theorem phaseTermTrace_polyTime :
    TracePolyTime (fun x : TermCountInput => phaseTermTrace x.1 x.2) encTermCountInput encSignedOption := by
  have hp := fst encPhaseTermContext encUnary
  have hl := range.comp (snd encPhaseTermContext encUnary)
  obtain ⟨trialBound, ht, ht'⟩ :=
    TracePolyTime.exists_step_bound hp hl attemptTrialTrace_polyTime
  obtain ⟨fusionBound, hf, hf'⟩ :=
    TracePolyTime.exists_step_bound hp hl attemptFusionTrace_polyTime
  have hpoly := (ht.add hf).add (PolyBounded.const 2)
  refine TracePolyTime.foldUntil (step := termAttemptTrace) (finish := fun _ => none)
    hp hl (const 0 (encOut := encIntBin)) termAttemptTrace_polyTime (const none) hpoly ?_
  intro x a i h hi hh
  have ⟨ht, hz⟩ := ht' x i h hi hh
  have hrest : (attemptTrialTrace x.1.1 i h).2.2.length ≤ x.2.length :=
    (rawTrialTrace_remaining _ _ _ _ _ h).trans hh
  exact termAttempt_growth x.1.1 a i h (trialBound x) (fusionBound x) ht hz
    (hf' x i _ hi hrest).1

theorem phaseTermCap_unary : ComputableInPolyTime
    (fun x : ℕ × ℕ => phaseTermCap x.1 x.2) (encProd encUnary encUnary) encUnary := by
  have hJ := fst encUnary encUnary
  have hv := snd encUnary encUnary
  have h := unary_mul' (unary_mul' (const (2 ^ 21)) hJ)
    (unary_add' (unary_mul' hv hv) (const 1))
  exact h.of_enc_eq fun _ => congrArg encUnary (by simp only [phaseTermCap, pow_two])

/-- Add the trace's change of running sum to the incoming group header. -/
def addPhaseIncrement (order : ℕ) (header : ZMod order) (running : ℤ) :
    Option ℤ → Option (ZMod order) :=
  Option.map (fun label => header + (↑(label - running : ℤ) : ZMod order))

theorem branch_runPhaseTerm {b width n : ℕ} (x : PhaseTermContext) (w : Fin n → ℕ)
    (accumulator : Fin n) (hacc : w accumulator = x.2.2.1)
    (attempts : List (Program b width n (Option (ZMod x.1.2.1)) ×
      {wire : Fin n // accumulator ≠ wire})) (indices : List ℕ)
    (hmatch : List.Forall₂ (fun p i =>
      ProgramTrace.branch w p.1 =
        Option.map (fun z : ℤ => (z : ZMod x.1.2.1)) <$> attemptTrialTrace x i ∧
      w p.2.val = attemptTarget x i) attempts indices)
    (header : ZMod x.1.2.1) (running : ℤ) :
    ProgramTrace.branch w (runPhaseTerm x.2.1 x.2.2.2 accumulator attempts header running) =
      addPhaseIncrement x.1.2.1 header running <$>
        CommandTrace.foldUntil indices (termAttemptTrace x) (fun _ => none) running := by
  induction hmatch generalizing header running with
  | nil => rfl
  | @cons attempt i attempts indices hm _ ih =>
    rcases attempt with ⟨trial, target⟩
    rw [runPhaseTerm, List.foldr_cons]
    rw [ProgramTrace.branch_bind', hm.1, bind_map_left, CommandTrace.foldUntil_cons]
    simp only [termAttemptTrace, bind_assoc, map_bind]
    congr 1
    funext result
    cases result with
    | none => rfl
    | some label =>
      simp only [Option.map_some, Option.elim, acceptedAttempt, Int.cast_add]
      split
      · rw [ProgramTrace.branch_bind', branch_fusionTrace, hacc, hm.2]
        simp only [bind_map_left, afterFusion]
        congr 1
        funext negative
        cases negative
        · simp only [Bool.false_eq_true, ite_false, fusionSign, Sum.elim_inr, ProgramTrace.branch_pure,
            map_pure, addPhaseIncrement, Option.map_some]
          rw [add_sub_cancel_left]
        · simp only [ite_true, fusionSign, Sum.elim_inl]
          have hc : (running : ZMod x.1.2.1) + -(label : ZMod x.1.2.1) =
              ((running + -label : ℤ) : ZMod x.1.2.1) := by push_cast; rfl
          rw [hc]
          change ProgramTrace.branch w (runPhaseTerm x.2.1 x.2.2.2 accumulator attempts
              (header + -(label : ZMod x.1.2.1)) ((running + -label : ℤ) : ZMod x.1.2.1)) = _
          rw [ih]
          congr 1
          funext out
          cases out with
          | none => rfl
          | some value =>
            simp only [addPhaseIncrement, Option.map_some, Int.cast_sub, Int.cast_add, Int.cast_neg,
              Option.some.injEq]
            abel
      · simp only [pure_bind, Sum.elim_inl]
        exact ih header running


end LevelledHE.Lib.GSetupAlt
end
