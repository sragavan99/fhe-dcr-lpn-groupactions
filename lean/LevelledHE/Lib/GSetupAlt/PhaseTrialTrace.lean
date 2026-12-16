module

public import LevelledHE.Lib.GSetupAlt.PhaseTestTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G P2 TransitionArithmetic
open CommandTrace (emitEvents emitEvents_polyTime remaining_emitEvents Remaining)

abbrev TrialTraceInput := ℕ × ℕ × ℕ × ℕ × List Bool
abbrev encTrialTraceInput : TrialTraceInput ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd encUnary (encProd encNat encBits)))

def actorProposalsSize (b : ℕ) : ℕ := b ^ 2 * actorAttemptQubits b

def trialProposalStart (b width slot : ℕ) : ℕ :=
  phaseRunQubits b width + slot * actorAttemptQubits b

def trialTestsStart (b width : ℕ) : ℕ :=
  phaseRunQubits b width + actorProposalsSize b

def trialActorContinuation (b order width base : ℕ) (word : List Bool) (slot : ℕ) :
    CommandTrace (Option ℤ) := do
  let n := rawTrialQubits b width
  emitEvents (reversibleEvents n base (swapRegisters b (trialProposalStart b width slot) 1)) 0
  trialPointTrace b width base word
  emitEvents (reversibleEvents n base (swapRegisters b 1 (trialTestsStart b width + 1))) 0
  some <$> trialEstimateTrace b order (base + trialTestsStart b width)

/-- Replay a raw trial in a contiguous block and return its signed label if it succeeds. -/
def rawTrialTrace (b order width base : ℕ) (word : List Bool) : CommandTrace (Option ℤ) := do
  let slot ← actorSearchTrace b order (base + phaseRunQubits b width)
  slot.elim (pure none) (trialActorContinuation b order width base word)

theorem trialActorContinuation_remaining (b order width base : ℕ) (word : List Bool) (slot : ℕ) :
    Remaining (trialActorContinuation b order width base word slot) :=
  (remaining_emitEvents _ _).bind (fun _ =>
    (trialPointTrace_remaining b width base word).bind (fun _ =>
      (remaining_emitEvents _ _).bind (fun _ =>
        Remaining.map (trialEstimateTrace_remaining b order (base + trialTestsStart b width)))))

theorem rawTrialTrace_remaining (b order width base : ℕ) (word : List Bool) :
    Remaining (rawTrialTrace b order width base word) := by
  refine (actorSearchTrace_remaining b order _).bind ?_
  intro slot
  cases slot with
  | none => exact CommandTrace.remaining_pure _
  | some j => exact trialActorContinuation_remaining b order width base word j

theorem phaseRunSize_binary : ComputableInPolyTime (fun x : ℕ × ℕ => phaseRunQubits x.1 x.2)
    (encProd encUnary encUnary) encNat := by
  have hb := unary_to_binary.comp (fst encUnary encUnary)
  have hw := unary_to_binary.comp (snd encUnary encUnary)
  exact binary_add' (const 1) (binary_add' (binary_add' hb hw) hw)

theorem actorProposalsSize_binary : ComputableInPolyTime actorProposalsSize encUnary encNat := by
  have h := binary_mul' (binary_mul' unary_to_binary unary_to_binary) actorAttemptSize_binary
  exact h.of_enc_eq fun b => congrArg encNat (by simp only [actorProposalsSize, pow_two])

theorem rawTrialSize_binary : ComputableInPolyTime (fun x : ℕ × ℕ => rawTrialQubits x.1 x.2)
    (encProd encUnary encUnary) encNat := by
  have hb := fst encUnary encUnary
  exact binary_add' phaseRunSize_binary
    (binary_add' (actorProposalsSize_binary.comp hb) (trialTestSize_binary.comp hb))

private theorem trialActorContinuation_polyTime :
    TracePolyTime (fun x : TrialTraceInput × ℕ =>
      trialActorContinuation x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
      (encProd encTrialTraceInput encNat) (encOption encIntBin) := by
  have x := fst encTrialTraceInput encNat
  have hb := x.fst'
  have ho := x.snd'.fst'
  have hw := x.snd'.snd'.fst'
  have hbase := x.snd'.snd'.snd'.fst'
  have hword := x.snd'.snd'.snd'.snd'
  have hi := snd encTrialTraceInput encNat
  have hc := phaseRunSize_binary.comp (hb.prod hw)
  have hn := rawTrialSize_binary.comp (hb.prod hw)
  have hp := binary_add' hc (binary_mul' hi (actorAttemptSize_binary.comp hb))
  have ht := binary_add' hc (actorProposalsSize_binary.comp hb)
  have hs₁ := swapRegisters_polyTime.comp (hb.prod (hp.prod (const 1)))
  have hs₂ := swapRegisters_polyTime.comp (hb.prod ((const 1).prod (binary_add' ht (const 1))))
  have hr₁ := emitEvents_polyTime (reversibleEvents_polyTime.comp ((hn.prod hbase).prod hs₁)) (const 0)
  have hr₂ := emitEvents_polyTime (reversibleEvents_polyTime.comp ((hn.prod hbase).prod hs₂)) (const 0)
  have hpoint := trialPointTrace_polyTime.comp (hb.prod (hw.prod (hbase.prod hword)))
  have hest := trialEstimateTrace_polyTime.comp (hb.prod (ho.prod (binary_add' hbase ht)))
  have h := hr₁.seq (hpoint.seq (hr₂.seq (hest.map' (optionSome encIntBin))))
  exact h.of_eq fun _ => rfl

theorem rawTrialTrace_polyTime :
    TracePolyTime (fun x : TrialTraceInput => rawTrialTrace x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      encTrialTraceInput (encOption encIntBin) := by
  have x := id' (encIn := encTrialTraceInput)
  have hn := phaseRunSize_binary.comp (x.fst'.prod x.snd'.snd'.fst')
  have hselect := actorSearchTrace_polyTime.comp
    (x.fst'.prod (x.snd'.fst'.prod (binary_add' x.snd'.snd'.snd'.fst' hn)))
  let encIn := encProd encTrialTraceInput (encOption encNat)
  have hf : TracePolyTime (fun _ : TrialTraceInput × Option ℕ => CommandTrace.pure (none : Option ℤ))
      encIn (encOption encIntBin) := TracePolyTime.pure (const none)
  have hsome := trialActorContinuation_polyTime.comp
    ((fst encIn encNat).fst'.prod (snd encIn encNat))
  have hnext := TracePolyTime.optionElim (snd encTrialTraceInput (encOption encNat)) hf hsome
  exact (hselect.bindContext hnext).of_eq fun _ => rfl

theorem branch_rawTrial {b order width : ℕ} (base : ℕ) (pair : RawPointPair width)
    (word : List Bool) (hpair : ∀ i : Fin width,
      pair.1 i = word[i.val]?.getD false ∧ pair.2 i = word[width + i.val]?.getD false) :
    ProgramTrace.branch (fun i => base + i.val) (rawTrialProgram b order width pair) =
      Option.map (fun z : ℤ => (z : ZMod order)) <$> rawTrialTrace b order width base word := by
  let core := phaseRunQubits b width
  let proposals := b ^ 2 * actorAttemptQubits b
  let tests := trialTestQubits b
  let proposalWires : Fin proposals ↪ Fin (rawTrialQubits b width) :=
    (Fin.castAddEmb tests).trans (Fin.natAddEmb core)
  let testWires : Fin tests ↪ Fin (rawTrialQubits b width) :=
    (Fin.natAddEmb proposals).trans (Fin.natAddEmb core)
  let w (i : Fin (rawTrialQubits b width)) := base + i.val
  have hp : w ∘ proposalWires = fun i => (base + core) + i.val := by
    funext i
    change base + (core + i.val) = _
    omega
  have ht : w ∘ testWires = fun i => (base + (core + proposals)) + i.val := by
    funext i
    change base + (core + (proposals + i.val)) = _
    omega
  let pointWires : Fin core ↪ Fin (rawTrialQubits b width) := Fin.castAddEmb (proposals + tests)
  have hc : w ∘ pointWires = fun i => base + i.val := rfl
  have hpc := ProgramTrace.branch_rewire w pointWires (trialPointProgram b width pair)
  have hrev (gates : List ReversibleGate) :
      ProgramTrace.branch (b := b) (width := width) w (applyReversible gates) =
        emitEvents (reversibleEvents (rawTrialQubits b width) base gates) 0 :=
    branch_applyReversible base gates
  have hs := branch_prepareActor b order width (base + core)
  have hpoint := branch_trialPointProgram (b := b) base pair word hpair
  have htest := branch_trialEstimate b order width (base + (core + proposals))
  let body (slot : Option (Fin (b ^ 2))) : Program b width (rawTrialQubits b width) (Option (ZMod order)) :=
    match slot with
    | none => pure none
    | some j => do
      let start := proposalWires (blockWires j ⟨0, by unfold actorAttemptQubits; omega⟩)
      applyReversible (swapRegisters b start.val 1)
      (trialPointProgram b width pair).rewire pointWires
      applyReversible (swapRegisters b 1 (core + proposals + 1))
      some <$> (trialEstimateProgram b order width).rewire testWires
  let bodyTrace (slot : Option ℕ) : CommandTrace (Option ℤ) :=
    slot.elim (pure none) (trialActorContinuation b order width base word)
  let castLabel := Option.map (fun z : ℤ => (z : ZMod order))
  have hb (slot : Option (Fin (b ^ 2))) :
      ProgramTrace.branch w (body slot) = castLabel <$> bodyTrace (slot.map Fin.val) := by
    cases slot with
    | none => rfl
    | some j =>
      have hj : (proposalWires (blockWires j ⟨0, by unfold actorAttemptQubits; omega⟩)).val =
          trialProposalStart b width j.val := by
        change core + (finProdFinEquiv (j, (⟨0, _⟩ : Fin (actorAttemptQubits b)))).val = _
        rw [finProdFinEquiv_apply_val]
        dsimp only [trialProposalStart, core, Fin.val_mk]
        ring
      simp only [body, bodyTrace, Option.map_some, Option.elim, trialActorContinuation,
        ProgramTrace.branch_bind', hrev, hpc, ProgramTrace.branch_rewire, ProgramTrace.branch_map]
      erw [hj, hc, ht, hpoint, htest]
      simp only [map_bind, Functor.map_map, castLabel, Option.map_some,
        trialTestsStart, actorProposalsSize, core, proposals]
  change ProgramTrace.branch w (((prepareActor b order width).rewire proposalWires) >>= body) =
    castLabel <$> (actorSearchTrace b order (base + core) >>= bodyTrace)
  rw [ProgramTrace.branch_bind', ProgramTrace.branch_rewire, hp, map_bind]
  simp only [hb]
  calc
    _ = ((Option.map Fin.val <$> ProgramTrace.branch (fun i => base + core + i.val)
        (prepareActor b order width)) >>= fun a => castLabel <$> bodyTrace a) := by
      rw [bind_map_left]
    _ = _ := by rw [hs]

end LevelledHE.Lib.GSetupAlt
end
