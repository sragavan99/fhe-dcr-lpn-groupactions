module

public import LevelledHE.Lib.GSetupAlt.PhaseGateTrace
public import LevelledHE.Defs.G.LaneProgram
public import LevelledHE.Lib.Main.FormatTime
import LevelledHE.Sanity.Samplers
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open P2 G Lib.GSetupAlt

/-- The two commands emitted for one measured fair bit. -/
def fairBitEvents (wire : ℕ) : List CommandEvent :=
  [(CommandTrace.gateWord (.h wire), 0), (CommandTrace.measureWord wire, 1)]

/-- A fair word visits the coin wires in order, consuming one history bit for each wire. -/
theorem branch_fairWord {b width n count : ℕ} (place : Fin n → ℕ) (wires : Fin count → Fin n)
    (history : List Bool) :
    ProgramTrace.branch place (fairWord (κ := b) (width := width) wires) history =
      ((List.ofFn fun i => place (wires i)).flatMap fairBitEvents,
        (fun i => history[i.val]?.getD false), history.drop count) := by
  induction count generalizing history with
  | zero =>
    have he : (Fin.elim0 : Fin 0 → Bool) = fun i => history[i.val]?.getD false :=
      funext fun i => Fin.elim0 i
    simp only [fairWord, pure, List.ofFn_zero, List.flatMap_nil, List.drop_zero, he]
    rfl
  | succ count ih =>
    rw [fairWord, ProgramTrace.branch_bind']
    simp only [ProgramTrace.branch_bind', ProgramTrace.branch_pure]
    have hbit : ProgramTrace.branch place (Program.fairBit (κ := b) (p := width) (wires 0)) history =
        (fairBitEvents (place (wires 0)), history.headD false, history.drop 1) := rfl
    have hc : Fin.cons (α := fun _ : Fin (count + 1) => Bool) (history.headD false)
        (fun i => (history.drop 1)[i.val]?.getD false) = fun i => history[i.val]?.getD false := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · cases history <;> rfl
      · cases history <;> rfl
    simp only [bind, CommandTrace.bind, hbit, ih, pure, CommandTrace.pure, List.append_nil,
      List.ofFn_succ, List.flatMap_cons, hc, List.drop_drop, Nat.add_comm 1 count]

def fairWordEvents (base count : ℕ) : List CommandEvent :=
  (List.range count).flatMap (fun i => fairBitEvents (base + i))

def observedWord (count : ℕ) (history : List Bool) : List Bool :=
  (List.range count).map (fun i => history[i]?.getD false)

def fairWordTrace (base count : ℕ) : CommandTrace (List Bool) :=
  fun history => (fairWordEvents base count, observedWord count history, history.drop count)

private theorem ofFn_eq_range_map {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.ofFn fun i : Fin n => f i.val) = (List.range n).map f := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem branch_fairWord_contiguous {b width n count : ℕ} (place : Fin n → ℕ)
    (wires : Fin count → Fin n) (base : ℕ) (h : ∀ i, place (wires i) = base + i.val)
    (history : List Bool) :
    let trace := ProgramTrace.branch place (fairWord (κ := b) (width := width) wires) history
    (trace.1, List.ofFn trace.2.1, trace.2.2) = fairWordTrace base count history := by
  rw [branch_fairWord]
  simp only [fairWordTrace, fairWordEvents, observedWord, h, ofFn_eq_range_map count (base + ·),
    ofFn_eq_range_map count (fun i => history[i]?.getD false), List.flatMap_map]

theorem fairBitEvents_polyTime : ComputableInPolyTime fairBitEvents encNat encCommandEvents := by
  let enc := encCommandEvent
  have hh := hWord_polyTime.prod (const (encIn := encNat) (encOut := encUnary) 0)
  have hm := measureWord_polyTime.prod (const (encIn := encNat) (encOut := encUnary) 1)
  exact (cons enc).comp (hh.prod ((cons enc).comp (hm.prod (const []))))

theorem fairWordEvents_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ => fairWordEvents x.1 x.2) (encProd encNat encUnary) encCommandEvents := by
  have hstep := fairBitEvents_polyTime.comp
    (binary_add' (fst encNat encUnary) (unary_to_binary.comp (snd encNat encUnary)))
  exact flatMapWith hstep (fst encNat encUnary) (range.comp (snd encNat encUnary))

theorem observedWord_polyTime :
    ComputableInPolyTime (fun x : ℕ × List Bool => observedWord x.1 x.2)
      (encProd encUnary encBits) encBits := by
  exact listToBits.comp (mapWith (bitsGetD false) (snd encUnary encBits) (range.comp (fst encUnary encBits)))

theorem fairWordTrace_polyTime :
    TracePolyTime (fun x : ℕ × ℕ => fairWordTrace x.1 x.2) (encProd encNat encUnary) encBits := by
  let encArgs := encProd encNat encUnary
  have ha := fst encArgs encBits
  have hh := snd encArgs encBits
  exact (fairWordEvents_polyTime.comp ha).prod
    ((observedWord_polyTime.comp (ha.snd'.prod hh)).prod (bitsDropWithInput hh ha.snd'))

def fairNatTrace (base count : ℕ) : CommandTrace ℕ := fun history =>
  let trace := fairWordTrace base count history
  (trace.1, natOfBits trace.2.1, trace.2.2)

theorem branch_fairNat {b width n count : ℕ} (place : Fin n → ℕ)
    (wires : Fin count → Fin n) (base : ℕ) (h : ∀ i, place (wires i) = base + i.val) :
    ProgramTrace.branch place (wordNat <$> fairWord (κ := b) (width := width) wires) =
      fairNatTrace base count := by
  rw [ProgramTrace.branch_map]
  funext history
  have hh := congrArg (fun r : List CommandEvent × List Bool × List Bool =>
    (r.1, natOfBits r.2.1, r.2.2)) (branch_fairWord_contiguous (b := b) (width := width) place wires base h history)
  let trace := ProgramTrace.branch place (fairWord (κ := b) (width := width) wires) history
  change (trace.1 ++ [], wordNat trace.2.1, trace.2.2) = _
  rw [List.append_nil]
  simpa only [trace, wordNat, fairNatTrace, Sanity.Samplers.natOfBits_ofFn] using hh

theorem fairNatTrace_polyTime :
    TracePolyTime (fun x : ℕ × ℕ => fairNatTrace x.1 x.2) (encProd encNat encUnary) encNat := by
  have ht : ComputableInPolyTime _ _ _ := fairWordTrace_polyTime
  exact ht.fst'.prod ((Lib.Main.natOfBits_polyTime.comp ht.snd'.fst').prod ht.snd'.snd')


theorem fairWordEvents_encodedLength (base count : ℕ) :
    (encCommandEvents (fairWordEvents base count)).length ≤
      2 * count * (4 * (encNat (base + count)).length + 25) := by
  have hlen : (fairWordEvents base count).length ≤ 2 * count := by
    simp only [fairWordEvents, List.length_flatMap, fairBitEvents, List.length_cons, List.length_nil,
      List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    omega
  calc
    _ ≤ (2 * count) * (2 * (2 * (encNat (base + count)).length + 12) + 1) := ?_
    _ = _ := by ring
  refine length_encList_le_mul encCommandEvent (l := fairWordEvents base count) hlen ?_
  rintro ⟨word, cost⟩ hm
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hm
  have hi' := List.mem_range.mp hi
  have hl := length_encNat_mono (show base + i ≤ base + count by omega)
  simp only [fairBitEvents, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h
  · cases h
    have hw : (CommandTrace.gateWord (.h (base + i))).length = 5 + (encNat (base + i)).length := by
      change ([(false), false, true, false, false] ++ encNat (base + i)).length = _
      simp; omega
    simp only [encCommandEvent, Cslib.Encoding.length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate, hw]
    omega
  · cases h
    simp only [encCommandEvent, Cslib.Encoding.length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate, CommandTrace.measureWord, List.length_cons]
    omega

/-- After the angle draw, the selected phase correction is followed by one Hadamard and a
measurement on the retained wire. -/
def quarterTurnEvents (wire theta : ℕ) : List CommandEvent :=
  List.replicate (6 * theta % 8) (CommandTrace.gateWord (.t wire), 0) ++ fairBitEvents wire

def quarterTurnTrace (wire theta : ℕ) : CommandTrace Bool := fun history =>
  (quarterTurnEvents wire theta, history.headD false, history.drop 1)

theorem branch_quarterTurn {b width n : ℕ} (place : Fin n → ℕ) (theta : Fin 4) (wire : Fin n) :
    ProgramTrace.branch place (quarterTurnMeasurement (b := b) (width := width) theta wire) =
      quarterTurnTrace (place wire) theta.val := by
  have hseq (xs : List ℕ) :
      (xs.forM fun _ => CommandTrace.emit (CommandTrace.gateWord (.t (place wire)))) =
        CommandTrace.emitEvents
          (List.replicate xs.length (CommandTrace.gateWord (.t (place wire)), 0)) 0 := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      change (CommandTrace.emit (CommandTrace.gateWord (.t (place wire))) >>= fun _ =>
        xs.forM fun _ => CommandTrace.emit (CommandTrace.gateWord (.t (place wire)))) = _
      rw [ih]
      rfl
  unfold quarterTurnMeasurement
  simp only [ProgramTrace.branch_bind', ProgramTrace.branch_forM, branch_gate_t,
    branch_gate_h, branch_measureBit, hseq, List.length_range]
  funext history
  change (List.replicate _ _ ++ fairBitEvents _, (history.drop 0).headD false, (history.drop 0).drop 1) = _
  simp only [List.drop_zero, quarterTurnTrace, quarterTurnEvents]

theorem quarterTurnTrace_polyTime :
    TracePolyTime (fun x : ℕ × ℕ => quarterTurnTrace x.1 x.2) (encProd encNat encNat) encBool := by
  let encArgs := encProd encNat encNat
  have hw := fst encNat encNat
  have hp := binary_mod' (binary_mul' (const 6) (snd encNat encNat)) (const 8)
  have hn := binary_to_unary_bounded hp (const 8) (fun x => (Nat.mod_lt (6 * x.2) (by decide)).le)
  have hts := ComputableInPolyTime.replicate hn ((tWord_polyTime.comp hw).prod (const (encOut := encUnary) 0))
  have he : ComputableInPolyTime (fun x : ℕ × ℕ => quarterTurnEvents x.1 x.2) encArgs encCommandEvents :=
    (listAppend encCommandEvent).comp (hts.prod (fairBitEvents_polyTime.comp hw))
  let hh := snd encArgs encBits
  exact (he.comp (fst encArgs encBits)).prod
    (((headD (encA := encBool) (encL := encBits) false).comp hh).prod (bitsDropWithInput hh (const 1)))


end LevelledHE.Lib.GReadAlt

end
