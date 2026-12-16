module

public import LevelledHE.Lib.GSetupAlt.PhaseTraceLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime Lib.GSetupAlt
open Cslib.Encoding (length_encProd)
open CommandTrace (Remaining)

private def appendTrace {α ι : Type}
    (step : α → ι → CommandTrace α) (acc : List CommandEvent × α × List Bool) (i : ι) :
    List CommandEvent × α × List Bool :=
  let out := step acc.2.1 i acc.2.2
  (acc.1 ++ out.1, out.2)

private theorem appendTrace_foldl_eq {α ι : Type} (step : α → ι → CommandTrace α) (xs : List ι)
    (a : α) (h : List Bool) (events : List CommandEvent) :
    xs.foldl (appendTrace step) (events, a, h) =
      let out := xs.foldlM step a h
      (events ++ out.1, out.2) := by
  induction xs generalizing a h events with
  | nil =>
    change (events, a, h) = (events ++ [], a, h)
    rw [List.append_nil]
  | cons i xs ih =>
    simp only [List.foldl_cons, appendTrace]
    rw [ih, List.foldlM_cons]
    simp only [bind, CommandTrace.bind, List.append_assoc]

/-- A trace fold with bounded value growth and shrinking history has polynomial time even
when the event count of a step depends on the current state. Every reachable encoded state
is bounded by its initial size and the sum of the per-step storage increases. -/
theorem traceFoldlM_of_valueGrowth {γ π α ι : Type}
    {encIn : γ ↪ List Bool} {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encI : ι ↪ List Bool}
    {par : γ → π} {list : γ → List ι} {init : γ → α} {step : π → α → ι → CommandTrace α}
    {growth : γ → ℕ}
    (hp : ComputableInPolyTime par encIn encP)
    (hl : ComputableInPolyTime list encIn (encList encI))
    (hi : ComputableInPolyTime init encIn encA)
    (hs : TracePolyTime (fun x : (π × α) × ι => step x.1.1 x.1.2 x.2)
      (encProd (encProd encP encA) encI) encA)
    (hg : PolyBounded (fun x => (encIn x).length) growth)
    (hvalue : ∀ x a i h, i ∈ list x →
      (encA (step (par x) a i h).2.1).length ≤ (encA a).length + growth x)
    (hremain : ∀ x a i, i ∈ list x → Remaining (step (par x) a i)) :
    TracePolyTime (fun x => (list x).foldlM (step (par x)) (init x)) encIn encA := by
  let input := encProd encIn encBits
  let A := encTraceResult encA
  let E := encCommandEvents
  let count (x : γ × List Bool) := (encList encI (list x.1)).length
  let valueCap (x : γ × List Bool) := (encA (init x.1)).length + count x * growth x.1
  let stepSize (x : γ × List Bool) :=
    2 * (2 * (2 * (encP (par x.1)).length + 1 + valueCap x) + 1 + count x) + 1 + x.2.length
  obtain ⟨c, d, hsize⟩ := hs.polyBounded_length.exists_le
  let eventsCap (x : γ × List Bool) := c * (stepSize x + 1) ^ d
  let accCap (x : γ × List Bool) := 2 * (count x * eventsCap x) + 2 * valueCap x + x.2.length + 2
  have harg := fst encIn encBits
  have hhist := snd encIn encBits
  have hcount : PolyBounded (fun x => (input x).length) count := (hl.comp harg).polyBounded_length
  have hg' := hg.comp harg.polyBounded_length
  have ha : PolyBounded (fun x => (input x).length) valueCap :=
    ((hi.comp harg).polyBounded_length).add (hcount.mul hg')
  have hparam := (hp.comp harg).polyBounded_length
  have hhistory : PolyBounded (fun x => (input x).length) (fun x => x.2.length) := hhist.polyBounded_length
  have hstepSize : PolyBounded (fun x => (input x).length) stepSize :=
    ((((PolyBounded.const 2).mul (((((PolyBounded.const 2).mul
      ((((PolyBounded.const 2).mul hparam).add (PolyBounded.const 1)).add ha)).add
      (PolyBounded.const 1)).add hcount))).add (PolyBounded.const 1)).add hhistory)
  have hevents : PolyBounded (fun x => (input x).length) eventsCap :=
    (PolyBounded.const c).mul ((hstepSize.add (PolyBounded.const 1)).pow d)
  have hacc : PolyBounded (fun x => (input x).length) accCap :=
    ((((PolyBounded.const 2).mul (hcount.mul hevents)).add ((PolyBounded.const 2).mul ha)).add
      hhistory).add (PolyBounded.const 2)
  have hx := fst (encProd encP A) encI
  have hj := snd (encProd encP A) encI
  have hrun := ComputableInPolyTime.comp hs (((hx.fst'.prod hx.snd'.snd'.fst').prod hj).prod hx.snd'.snd'.snd')
  have happend := (listAppend encCommandEvent).comp (hx.snd'.fst'.prod hrun.fst')
  have hstep : ComputableInPolyTime
      (fun x : (π × (List CommandEvent × α × List Bool)) × ι =>
        appendTrace (step x.1.1) x.1.2 x.2) (encProd (encProd encP A) encI) A :=
    happend.prod hrun.snd'
  have hinit := (const (encOut := E) []).prod ((hi.comp harg).prod hhist)
  let invariant (x : γ × List Bool) (visited : List ι) (state : List CommandEvent × α × List Bool) :=
    state.2.2.length ≤ x.2.length ∧
    (encA state.2.1).length ≤ (encA (init x.1)).length + visited.length * growth x.1 ∧
    (E state.1).length ≤ visited.length * eventsCap x
  have hfold := (foldlWith_spec (step := fun p => appendTrace (step p)) (hp.comp harg) (hl.comp harg)
    hinit hstep invariant ?_ ?_ hacc ?_).1
  · apply hfold.of_enc_eq
    intro x
    apply congrArg A
    simpa only [Function.comp_apply, List.nil_append] using
      (appendTrace_foldl_eq (step (par x.1)) (list x.1) (init x.1) x.2 []).symm
  · intro x
    change x.2.length ≤ x.2.length ∧ (encA (init x.1)).length ≤
      (encA (init x.1)).length + 0 * growth x.1 ∧ (E []).length ≤ 0 * eventsCap x
    simp [E, encCommandEvents]
  · intro x visited state i hprefix hInv
    obtain ⟨hh, hv, he⟩ := hInv
    have hi' : i ∈ list x.1 := hprefix.subset (by simp)
    have hlength : visited.length ≤ count x := by
      have hp := hprefix.length_le.trans (SizedListEncoding.length_le
        (encA := encI) (encL := encList encI) (list x.1))
      simp only [List.length_append, List.length_singleton, count] at hp ⊢
      omega
    have hv' : (encA state.2.1).length ≤ valueCap x :=
      hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlength) _)
    let out := step (par x.1) state.2.1 i state.2.2
    have hb := hsize (((par x.1, state.2.1), i), state.2.2)
    have hlen := length_le_encList_of_mem encI hi'
    have hinput : (encProd (encProd (encProd encP encA) encI) encBits
        (((par x.1, state.2.1), i), state.2.2)).length ≤ stepSize x := by
      change (encI i).length ≤ count x at hlen
      simp only [stepSize, length_encProd, encBits_apply]
      omega
    have hout := hb.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hinput) d))
    change (A out).length ≤ eventsCap x at hout
    have hE : (E out.1).length ≤ eventsCap x := by
      simp only [A, encTraceResult, length_encProd, encBits_apply] at hout
      exact (show (E out.1).length ≤ 2 * (E out.1).length + 1 +
        (2 * (encA out.2.1).length + 1 + out.2.2.length) by omega).trans hout
    change out.2.2.length ≤ x.2.length ∧ _ ∧
       (E (state.1 ++ out.1)).length ≤ (visited ++ [i]).length * eventsCap x
    refine ⟨(hremain x.1 state.2.1 i hi' state.2.2).trans hh, ?_, ?_⟩
    · have hval := hvalue x.1 state.2.1 i state.2.2 hi'
      change (encA out.2.1).length ≤ _ at hval
      change (encA out.2.1).length ≤ (encA (init x.1)).length + (visited ++ [i]).length * growth x.1
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [E, encCommandEvents, Cslib.Encoding.encList_append, List.length_append,
        List.length_singleton, Nat.add_mul, Nat.one_mul] at he hE ⊢
      omega
  · intro x visited state hprefix hInv
    obtain ⟨hh, hv, he⟩ := hInv
    have hp : visited.length ≤ count x := hprefix.length_le.trans
      (SizedListEncoding.length_le (encA := encI) (encL := encList encI) (list x.1))
    have hv' := hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (growth x.1) hp) _)
    have he' := he.trans (Nat.mul_le_mul_right (eventsCap x) hp)
    change (encA state.2.1).length ≤ valueCap x at hv'
    simp only [accCap, length_encProd, encBits_apply]
    omega

end LevelledHE.Lib.GReadAlt

end
