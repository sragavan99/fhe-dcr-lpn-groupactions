module

public import LevelledHE.Lib.GSetupAlt.PhasePointTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G P2
open CommandTrace (emit emitEvents emitEvents_polyTime gateWord remaining_emitEvents Remaining)

abbrev PlacedGroupInput := ℕ × ℕ × ℕ
abbrev encPlacedGroupInput : PlacedGroupInput ↪ List Bool :=
  encProd encUnary (encProd encNat encNat)

def actorAttemptTrace (b order base : ℕ) : CommandTrace Bool := do
  emitEvents ((placedWires base b).map fun i => gateEvent (.h i)) 0
  emitEvents (reversibleEvents (actorAttemptQubits b) base (TransitionArithmetic.actorComparison b order).gates) 0
  CommandTrace.read (CommandTrace.measureWord (base + b))

theorem actorAttemptTrace_remaining (b order base : ℕ) :
    Remaining (actorAttemptTrace b order base) :=
  (remaining_emitEvents _ _).bind (fun _ => (remaining_emitEvents _ _).bind
    (fun _ => CommandTrace.remaining_read _))

theorem actorAttemptSize_binary : ComputableInPolyTime actorAttemptQubits encUnary encNat := by
  have h := binary_add' unary_to_binary (const 1)
  exact binary_add' h h

theorem actorAttemptTrace_polyTime :
    TracePolyTime (fun x : PlacedGroupInput => actorAttemptTrace x.1 x.2.1 x.2.2)
      encPlacedGroupInput encBool := by
  have hb := fst encUnary encNatPair
  have hx := snd encUnary encNatPair
  have hH := emitEvents_polyTime
    ((ComputableInPolyTime.map (hWord_polyTime.prod (const 0 (encOut := encUnary)))).comp
      (placedWires_polyTime.comp (hx.snd'.prod hb))) (const 0)
  have hLocal := actorComparison_polyTime.comp (hb.prod hx.fst')
  have hCount := actorAttemptSize_binary.comp hb
  have hPlaced := reversibleEvents_polyTime.comp ((hCount.prod hx.snd').prod hLocal)
  have hCompare := emitEvents_polyTime hPlaced (const 0)
  have hMeasure := TracePolyTime.read (measureWord_polyTime.comp
    (binary_add' hx.snd' (unary_to_binary.comp hb)))
  exact hH.seq (hCompare.seq hMeasure)

theorem branch_actorAttempt (b order width base : ℕ) :
    ProgramTrace.branch (fun i => base + i.val) (actorAttemptProgram b order width) =
      actorAttemptTrace b order base := by
  unfold actorAttemptProgram actorAttemptTrace
  simp only [ProgramTrace.branch_bind', branch_applyReversible, branch_measureBit]
  congr 1
  rw [ProgramTrace.branch_forM]
  have he : (fun i : Fin b =>
      ProgramTrace.branch (b := b) (width := width) (fun j : Fin (actorAttemptQubits b) => base + j.val)
        (Program.applyGate (.h ((Fin.castAddEmb 1).trans (Fin.castAddEmb (b + 1)) i))
          ((Fin.castAddEmb 1).trans (Fin.castAddEmb (b + 1)) i).isLt)) =
      (fun i => emitEvents [gateEvent (.h (base + i.val))] 0) := rfl
  rw [he, forM_emitEvents, placedWires, ← finRange_values, List.map_map]
  rw [← List.map_eq_flatMap, List.map_map]
  rfl

def actorSearchStep (b order base i : ℕ) : CommandTrace (Option ℕ) :=
  (fun accepted => if accepted then some i else none) <$>
    actorAttemptTrace b order (base + i * actorAttemptQubits b)

/-- Replay the actor proposals up to and including the first accepted proposal. -/
def actorSearchTrace (b order base : ℕ) : CommandTrace (Option ℕ) :=
  CommandTrace.firstSuccess (List.range (b ^ 2)) (actorSearchStep b order base)

theorem actorSearchStep_remaining (b order base i : ℕ) : Remaining (actorSearchStep b order base i) :=
  Remaining.map (actorAttemptTrace_remaining b order (base + i * actorAttemptQubits b))

theorem actorSearchTrace_remaining (b order base : ℕ) : Remaining (actorSearchTrace b order base) :=
  Remaining.firstSuccess (actorSearchStep_remaining b order base) _

private theorem actorSearchStep_polyTime :
    TracePolyTime (fun x : PlacedGroupInput × ℕ => actorSearchStep x.1.1 x.1.2.1 x.1.2.2 x.2)
      (encProd encPlacedGroupInput encUnary) (encOption encNat) := by
  have hx := fst encPlacedGroupInput encUnary
  have hi := unary_to_binary.comp (snd encPlacedGroupInput encUnary)
  have hbase := binary_add' hx.snd'.snd' (binary_mul' hi (actorAttemptSize_binary.comp hx.fst'))
  have hattempt := actorAttemptTrace_polyTime.comp (hx.fst'.prod (hx.snd'.fst'.prod hbase))
  let encIn := encProd encPlacedGroupInput encUnary
  have ht := snd encIn encBool
  have hv := hi.comp (fst encIn encBool)
  have hout := ite' ht ((optionSome encNat).comp hv) (const (none : Option ℕ))
  exact hattempt.bind (body := fun x a => Pure.pure (if a then some x.2 else none)) (TracePolyTime.pure hout)

theorem actorSearchTrace_polyTime :
    TracePolyTime (fun x : PlacedGroupInput => actorSearchTrace x.1 x.2.1 x.2.2)
      encPlacedGroupInput (encOption encNat) := by
  have hb := fst encUnary encNatPair
  have hlist : ComputableInPolyTime (fun x : PlacedGroupInput => List.range (x.1 ^ 2))
      encPlacedGroupInput (encList encUnary) :=
    (range.comp (unary_mul' hb hb)).of_enc_eq (fun x => by rw [pow_two]; rfl)
  have h := TracePolyTime.firstSuccess (encP := encPlacedGroupInput) (encA := encNat)
    (step := fun x => actorSearchStep x.1 x.2.1 x.2.2)
    id' hlist actorSearchStep_polyTime
    (fun x i => actorSearchStep_remaining x.1 x.2.1 x.2.2 i)
  exact h.of_eq fun _ => rfl

theorem branch_prepareActor (b order width base : ℕ) :
    Option.map Fin.val <$>
      ProgramTrace.branch (fun i => base + i.val) (prepareActor b order width) =
      actorSearchTrace b order base := by
  unfold prepareActor actorSearchTrace
  rw [← finRange_values]
  generalize List.finRange (b ^ 2) = slots
  induction slots with
  | nil => rfl
  | cons i slots ih =>
    simp only [List.foldr_cons, List.map_cons, ProgramTrace.branch_bind', ProgramTrace.branch_rewire,
      CommandTrace.firstSuccess, actorSearchStep, map_bind, bind_map_left]
    have hw : (fun j : Fin (b ^ 2 * actorAttemptQubits b) => base + j.val) ∘
        blockWires i = fun j => base + i.val * actorAttemptQubits b + j.val := by
      funext j
      change base + (finProdFinEquiv (i, j)).val = _
      rw [finProdFinEquiv_apply_val]
      change base + (j.val + actorAttemptQubits b * i.val) = _
      ring
    rw [hw, branch_actorAttempt]
    congr
    funext accepted
    cases accepted with
    | false => simpa only [Bool.false_eq_true, ite_false, Option.isSome_none, CommandTrace.firstSuccess, actorSearchStep, bind_map_left] using ih
    | true => rfl

end LevelledHE.Lib.GSetupAlt
end
