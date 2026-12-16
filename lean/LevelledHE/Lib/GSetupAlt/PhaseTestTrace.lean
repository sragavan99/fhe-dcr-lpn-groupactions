module

public import LevelledHE.Lib.GSetupAlt.PhaseActorTrace
public import LevelledHE.Lib.GSetupAlt.PhaseEstimateMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G P2 TransitionArithmetic
open CommandTrace (emit emitEvents emitEvents_polyTime gateWord remaining_emitEvents Remaining)

private theorem traceBind {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ec : γ ↪ List Bool} {f : γ → CommandTrace α} {g : γ × α → CommandTrace β}
    (hf : TracePolyTime f ec ea) (hg : TracePolyTime g (encProd ec ea) eb) :
    TracePolyTime (fun x => f x >>= fun a => g (x, a)) ec eb :=
  hf.bind (body := fun x a => g (x, a)) hg

abbrev TrialTestInput := ℕ × ℕ × ℕ × ℕ × Bool
abbrev encTrialTestInput : TrialTestInput ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd encNat (encProd encNat encBool)))

def testPhaseTrace (base : ℕ) (sine : Bool) : CommandTrace Unit :=
  emitEvents (if sine then List.replicate 6 (gateEvent (.t base)) else []) 0

def testResetTrace (base : ℕ) (bit : Bool) : CommandTrace Bool :=
  if bit then flipTrace base >>= fun _ => pure bit else pure bit

def hadamardTestTrace (b order base constant : ℕ) (sine : Bool) : CommandTrace Bool := do
  emit (gateWord (.h base))
  emitEvents (reversibleEvents (trialTestQubits b) base (controlledTranslation b order constant).gates) 0
  testPhaseTrace base sine
  emit (gateWord (.h base))
  let bit ← CommandTrace.read (CommandTrace.measureWord base)
  testResetTrace base bit

theorem testResetTrace_remaining (base : ℕ) (bit : Bool) : Remaining (testResetTrace base bit) := by
  cases bit
  · exact CommandTrace.remaining_pure _
  · exact (remaining_emitEvents _ _).bind (fun _ => CommandTrace.remaining_pure _)

theorem hadamardTestTrace_remaining (b order base constant : ℕ) (sine : Bool) :
    Remaining (hadamardTestTrace b order base constant sine) := by
  unfold hadamardTestTrace
  exact (CommandTrace.remaining_emit _).bind (fun _ => (remaining_emitEvents _ _).bind
    (fun _ => (remaining_emitEvents _ _).bind (fun _ => (CommandTrace.remaining_emit _).bind
      (fun _ => (CommandTrace.remaining_read _).bind (testResetTrace_remaining _)))))

private theorem testResetTrace_polyTime :
    TracePolyTime (fun x : ℕ × Bool => testResetTrace x.1 x.2) (encProd encNat encBool) encBool :=
  TracePolyTime.ite (snd encNat encBool)
    ((flipTrace_polyTime.comp (fst encNat encBool)).seq (TracePolyTime.pure (snd encNat encBool)))
    (TracePolyTime.pure (snd encNat encBool))

theorem trialTestSize_binary : ComputableInPolyTime trialTestQubits encUnary encNat := by
  have hb := unary_to_binary
  exact binary_add' (binary_add' (const 1) hb) (binary_add' (binary_mul' (const 4) hb) (const 8))

theorem hadamardTestTrace_polyTime :
    TracePolyTime (fun x : TrialTestInput => hadamardTestTrace x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      encTrialTestInput encBool := by
  have hx := id' (encIn := encTrialTestInput)
  have hb := hx.fst'
  have ho := hx.snd'.fst'
  have hbase := hx.snd'.snd'.fst'
  have hk := hx.snd'.snd'.snd'.fst'
  have hs := hx.snd'.snd'.snd'.snd'
  have hh := TracePolyTime.emit (hWord_polyTime.comp hbase)
  have hlocal := controlledTranslation_polyTime.comp (hb.prod (ho.prod hk))
  have htranslated := reversibleEvents_polyTime.comp (((trialTestSize_binary.comp hb).prod hbase).prod hlocal)
  have hRev := emitEvents_polyTime htranslated (const 0)
  have ht := ComputableInPolyTime.replicate (const 6)
    ((tWord_polyTime.comp hbase).prod (const 0 (encOut := encUnary)))
  have hPhase := emitEvents_polyTime (ite' hs ht (const [])) (const 0)
  have hmeasure := TracePolyTime.read (measureWord_polyTime.comp hbase)
  have harg := fst encTrialTestInput encBool
  have hreset := testResetTrace_polyTime.comp (harg.snd'.snd'.fst'.prod (snd encTrialTestInput encBool))
  have hfinal := hmeasure.bind (body := fun x a => testResetTrace x.2.2.1 a) hreset
  exact hh.seq (hRev.seq (hPhase.seq (hh.seq hfinal)))

theorem branch_hadamardTest (b order width base constant : ℕ) (sine : Bool) :
    ProgramTrace.branch (fun i => base + i.val) (hadamardTest b order width constant sine) =
      hadamardTestTrace b order base constant sine := by
  unfold hadamardTest hadamardTestTrace
  rw [ProgramTrace.branch_bind', branch_gate_h]
  simp only [ProgramTrace.branch_bind', branch_applyReversible]
  have hTail : ∀ bit, ProgramTrace.branch (b := b) (width := width)
      (fun j : Fin (trialTestQubits b) => base + j.val) (do
        if bit then Program.flip ⟨0, by unfold trialTestQubits; omega⟩
        pure bit) = testResetTrace base bit := by
    intro bit
    cases bit <;> rfl
  cases sine
  · simp only [Bool.false_eq_true, ite_false, ProgramTrace.branch_bind',
      branch_measureBit, hTail]
    rfl
  · simp only [ite_true, ProgramTrace.branch_bind', branch_measureBit, hTail]
    rfl

def testBitsTrace (b order base constant : ℕ) (sine : Bool) (count : ℕ) : CommandTrace (List Bool) :=
  (List.range count).mapM fun _ => hadamardTestTrace b order base constant sine

def meanFromBits (count : ℕ) (bits : List Bool) : ℚ :=
  (((bits.map hadamardScore).sum : ℤ) : ℚ) / count

def trialMeanWithCount (x : TrialTestInput × ℕ) : CommandTrace ℚ :=
  meanFromBits x.2 <$> testBitsTrace x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2

def trialMeanTrace (b order base constant : ℕ) (sine : Bool) : CommandTrace ℚ :=
  trialMeanWithCount ((b, order, base, constant, sine), trialRepetitions b)

theorem trialMeanTrace_remaining (b order base constant : ℕ) (sine : Bool) :
    Remaining (trialMeanTrace b order base constant sine) := by
  unfold trialMeanTrace trialMeanWithCount
  refine Remaining.map ?_
  unfold testBitsTrace
  exact Remaining.mapM (fun _ => hadamardTestTrace_remaining b order base constant sine) _

private theorem testTotal_eq_mapM (t : CommandTrace Bool) (xs : List ℕ) (total : ℤ) :
    xs.foldlM (fun s _ => (fun a => s + hadamardScore a) <$> t) total =
      (fun bits => total + (bits.map hadamardScore).sum) <$> xs.mapM (fun _ => t) := by
  induction xs generalizing total with
  | nil => simp [List.foldlM_nil, List.mapM_nil]
  | cons i xs ih =>
    simp only [List.foldlM_cons, List.mapM_cons, bind_map_left, map_bind, ih]
    congr 1
    funext a
    simp only [← bind_pure_comp, pure_bind, List.map_cons, List.sum_cons, add_assoc]

theorem branch_trialMean (b order width base constant : ℕ) (sine : Bool) :
    ProgramTrace.branch (fun i => base + i.val) (trialMean b order width constant sine) =
      trialMeanTrace b order base constant sine := by
  simp only [trialMean, ProgramTrace.branch_bind', ProgramTrace.branch_foldlM, ProgramTrace.branch_pure,
    branch_hadamardTest]
  let t := hadamardTestTrace b order base constant sine
  let xs := List.range (trialRepetitions b)
  change ((xs.foldlM (fun a _ => (fun bit => a + hadamardScore bit) <$> t) 0) >>= fun a =>
      pure ((a : ℚ) / trialRepetitions b)) = _
  rw [testTotal_eq_mapM, bind_map_left]
  simp only [trialMeanTrace, trialMeanWithCount, testBitsTrace, meanFromBits, zero_add, ← bind_pure_comp]
  rfl

private theorem repetitions_unary : ComputableInPolyTime trialRepetitions encUnary encUnary := by
  have h := unary_mul' (const (2 ^ 18)) (unary_mul' (unary_add' id' (const 1)) (unary_add' id' (const 1)))
  exact h.of_enc_eq fun n => congrArg encUnary (by simp only [trialRepetitions, pow_two])

private theorem score_polyTime : ComputableInPolyTime hadamardScore encBool encIntBin := of_finite _

private theorem meanFromBits_polyTime :
    ComputableInPolyTime (fun x : ℕ × List Bool => meanFromBits x.1 x.2)
      (encProd encUnary (encList encBool)) encRat := by
  have hc := fst encUnary (encList encBool)
  have hb := snd encUnary (encList encBool)
  have hs := intBin_sum.comp ((ComputableInPolyTime.map score_polyTime).comp hb)
  exact rat_div' (rat_intCast.comp hs) (rat_natCast.comp (unary_to_binary.comp hc))

private theorem trialMeanCount_polyTime :
    TracePolyTime trialMeanWithCount (encProd encTrialTestInput encUnary) encRat := by
  let encIn := encProd encTrialTestInput encUnary
  have ht := fst encTrialTestInput encUnary
  have hc := snd encTrialTestInput encUnary
  have hbits := TracePolyTime.mapM (step := fun (x : TrialTestInput) (_ : ℕ) =>
    hadamardTestTrace x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ht (range.comp hc)
    (hadamardTestTrace_polyTime.comp (fst encTrialTestInput encUnary))
    (fun x _ => hadamardTestTrace_remaining x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
  let ei := encList encBool
  have hb := snd encIn ei
  have h := traceBind hbits
    (TracePolyTime.pure (meanFromBits_polyTime.comp ((hc.comp (fst encIn ei)).prod hb)))
  exact h.of_eq fun _ => rfl

private theorem trialMeanFamily_polyTime (count : ℕ → ℕ)
    (hc : ComputableInPolyTime count encUnary encUnary) :
    TracePolyTime (fun x : TrialTestInput =>
      trialMeanWithCount ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2), count x.1))
      encTrialTestInput encRat := by
  have hrep := hc.comp (id' (encIn := encTrialTestInput)).fst'
  have h := trialMeanCount_polyTime.comp (id'.prod hrep)
  exact h.of_eq fun x => by cases x; rfl

theorem trialMeanTrace_polyTime :
    TracePolyTime (fun x : TrialTestInput => trialMeanTrace x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      encTrialTestInput encRat := by
  unfold trialMeanTrace
  exact trialMeanFamily_polyTime trialRepetitions repetitions_unary

abbrev encTrialMeans := encList (encProd encRat encRat)

def trialMeansAt (b order base i : ℕ) : CommandTrace (ℚ × ℚ) := do
  let constant := 2 ^ i % order
  let cosine ← trialMeanTrace b order base constant false
  let sine ← trialMeanTrace b order base constant true
  pure (cosine, sine)

def trialMeansTrace (b order base : ℕ) : CommandTrace (List (ℚ × ℚ)) :=
  (List.range (b + 1)).mapM (trialMeansAt b order base)

/-- Estimate the trial's label as a binary signed integer representative. -/
def trialEstimateTrace (b order base : ℕ) : CommandTrace ℤ :=
  estimatedInt b order <$> trialMeansTrace b order base

theorem trialEstimateTrace_remaining (b order base : ℕ) :
    Remaining (trialEstimateTrace b order base) := by
  unfold trialEstimateTrace
  refine Remaining.map ?_
  unfold trialMeansTrace
  refine Remaining.mapM (fun i => ?_) _
  unfold trialMeansAt
  exact (trialMeanTrace_remaining b order base _ false).bind
    (fun _ => (trialMeanTrace_remaining b order base _ true).bind (fun _ => CommandTrace.remaining_pure _))

private theorem trialMeansAt_polyTime :
    TracePolyTime (fun x : PlacedGroupInput × ℕ => trialMeansAt x.1.1 x.1.2.1 x.1.2.2 x.2)
      (encProd encPlacedGroupInput encUnary) (encProd encRat encRat) := by
  let ei := encProd encPlacedGroupInput encUnary
  have hx := fst encPlacedGroupInput encUnary
  have hi := snd encPlacedGroupInput encUnary
  have hk := binary_mod' (binary_two_pow.comp hi) hx.snd'.fst'
  have hsetup (sine : Bool) := hx.fst'.prod (hx.snd'.fst'.prod (hx.snd'.snd'.prod (hk.prod (const sine (encOut := encBool)))))
  have hcos := trialMeanTrace_polyTime.comp (hsetup false)
  have hsin := trialMeanTrace_polyTime.comp (hsetup true)
  have hfirst := fst ei encRat
  have hz := fst (encProd ei encRat) encRat
  have hz' := snd (encProd ei encRat) encRat
  have hpair := traceBind (hsin.comp hfirst) (TracePolyTime.pure (hz.snd'.prod hz'))
  have h := traceBind hcos hpair
  exact h.of_eq fun _ => by
    simp only [trialMeansAt, Function.comp_apply]
    rfl


theorem trialEstimateTrace_polyTime :
    TracePolyTime (fun x : PlacedGroupInput => trialEstimateTrace x.1 x.2.1 x.2.2)
      encPlacedGroupInput encIntBin := by
  have hb := fst encUnary encNatPair
  have hr (x : PlacedGroupInput) (i : ℕ) : Remaining (trialMeansAt x.1 x.2.1 x.2.2 i) := by
    unfold trialMeansAt
    exact (trialMeanTrace_remaining x.1 x.2.1 x.2.2 _ false).bind
      (fun _ => (trialMeanTrace_remaining x.1 x.2.1 x.2.2 _ true).bind
        (fun _ => CommandTrace.remaining_pure _))
  have h := TracePolyTime.mapM (step := fun (x : PlacedGroupInput) => trialMeansAt x.1 x.2.1 x.2.2)
    id' (range.comp (unary_add' hb (const 1))) trialMeansAt_polyTime hr
  have hin := fst encPlacedGroupInput encTrialMeans
  have hm := snd encPlacedGroupInput encTrialMeans
  have hlabel := traceBind h
    (TracePolyTime.pure (estimatedInt_polyTime.comp (hin.fst'.prod (hin.snd'.fst'.prod hm))))
  exact hlabel.of_eq fun _ => by
    simp only [trialEstimateTrace, trialMeansTrace, Function.comp_apply, ← bind_pure_comp]
    rfl

theorem branch_trialEstimate (b order width base : ℕ) :
    ProgramTrace.branch (fun i => base + i.val) (trialEstimateProgram b order width) =
      (fun (i : ℤ) => (i : ZMod order)) <$> trialEstimateTrace b order base := by
  unfold trialEstimateProgram trialEstimateTrace trialMeansTrace
  rw [ProgramTrace.branch_bind', ProgramTrace.branch_mapM, ← finRange_values, List.mapM_map]
  have hmeans : ∀ i : Fin (b + 1), ProgramTrace.branch
      (fun j : Fin (trialTestQubits b) => base + j.val)
      (do
        let c ← trialMean b order width (2 ^ i.val % order) false
        let s ← trialMean b order width (2 ^ i.val % order) true
        pure (c, s)) = trialMeansAt b order base i.val := by
    intro i
    simp only [ProgramTrace.branch_bind', branch_trialMean, ProgramTrace.branch_pure, trialMeansAt]
  simp only [hmeans, ProgramTrace.branch_pure, ← bind_pure_comp, bind_assoc, pure_bind,
    estimatedInt_cast, Function.comp_def]

end LevelledHE.Lib.GSetupAlt
end
