module

public import LevelledHE.Lib.GSetupAlt.PhaseTrace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (length_encProd)

abbrev encCommandEvent : CommandEvent ↪ List Bool := encProd encBits encUnary
abbrev encCommandEvents : List CommandEvent ↪ List Bool := encList encCommandEvent
abbrev encTraceResult {α : Type} (encA : α ↪ List Bool) : List CommandEvent × α × List Bool ↪ List Bool :=
  encProd encCommandEvents (encProd encA encBits)

def TracePolyTime {γ α : Type} (f : γ → CommandTrace α) (encIn : γ ↪ List Bool) (encOut : α ↪ List Bool) : Prop :=
  ComputableInPolyTime (fun x : γ × List Bool => f x.1 x.2) (encProd encIn encBits) (encTraceResult encOut)

namespace TracePolyTime

variable {α β γ δ π : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encIn : γ ↪ List Bool}
  {encD : δ ↪ List Bool} {encP : π ↪ List Bool}

theorem pure {f : γ → α} (hf : ComputableInPolyTime f encIn encA) :
    TracePolyTime (fun x => CommandTrace.pure (f x)) encIn encA := by
  exact (const []).prod ((hf.comp (fst encIn encBits)).prod (snd encIn encBits))

theorem comp {f : γ → CommandTrace α} {g : δ → γ}
    (hf : TracePolyTime f encIn encA) (hg : ComputableInPolyTime g encD encIn) :
    TracePolyTime (fun x => f (g x)) encD encA := by
  have hc : ComputableInPolyTime (fun x : δ × List Bool => (g x.1, x.2))
      (encProd encD encBits) (encProd encIn encBits) :=
    (hg.comp (fst encD encBits)).prod (snd encD encBits)
  exact ComputableInPolyTime.comp hf hc

theorem emit {word : γ → List Bool} (hw : ComputableInPolyTime word encIn encBits) :
    TracePolyTime (fun x => CommandTrace.emit (word x)) encIn (Cslib.Encoding.encSubsingleton Unit) := by
  have hhead := (hw.comp (fst encIn encBits)).prod (const 0 (encOut := encUnary))
  have hevents := (cons encCommandEvent).comp (hhead.prod (const []))
  exact hevents.prod ((const ()).prod (snd encIn encBits))

theorem read {word : γ → List Bool} (hw : ComputableInPolyTime word encIn encBits) :
    TracePolyTime (fun x => CommandTrace.read (word x)) encIn encBool := by
  have hhead := (hw.comp (fst encIn encBits)).prod (const 1 (encOut := encUnary))
  have hevents := (cons encCommandEvent).comp (hhead.prod (const []))
  have hhist := snd encIn encBits
  have hbit := (headD (encA := encBool) (encL := encBits) false).comp hhist
  exact hevents.prod (hbit.prod (bitsDropWithInput hhist (const 1)))

theorem bind {f : γ → CommandTrace α} {body : γ → α → CommandTrace β}
    (hf : TracePolyTime f encIn encA)
    (hb : TracePolyTime (fun p : γ × α => body p.1 p.2) (encProd encIn encA) encB) :
    TracePolyTime (fun x => (f x).bind (body x)) encIn encB := by
  have ho := (fst encIn encBits).prod hf.snd'.fst'
  have hnext : ComputableInPolyTime (fun x : γ × List Bool =>
      body x.1 (f x.1 x.2).2.1 (f x.1 x.2).2.2) (encProd encIn encBits) (encTraceResult encB) :=
    ComputableInPolyTime.comp hb (ho.prod hf.snd'.snd')
  exact ((listAppend encCommandEvent).comp (hf.fst'.prod hnext.fst')).prod hnext.snd'

/-- Sequence two traces which share the same context and discard the first result. -/
theorem seq {f : γ → CommandTrace α} {g : γ → CommandTrace β}
    (hf : TracePolyTime f encIn encA) (hg : TracePolyTime g encIn encB) :
    TracePolyTime (fun x => f x >>= fun _ => g x) encIn encB :=
  hf.bind (body := fun x _ => g x) (hg.comp (fst encIn encA))

theorem map {f : γ → CommandTrace α} {out : α → β}
    (hf : TracePolyTime f encIn encA) (ho : ComputableInPolyTime out encA encB) :
    TracePolyTime (fun x => (f x).bind (fun a => CommandTrace.pure (out a))) encIn encB :=
  hf.bind (TracePolyTime.pure (ho.comp (snd encIn encA)))

theorem ite {test : γ → Bool} {left right : γ → CommandTrace α}
    (ht : ComputableInPolyTime test encIn encBool)
    (hl : TracePolyTime left encIn encA) (hr : TracePolyTime right encIn encA) :
    TracePolyTime (fun x => if test x then left x else right x) encIn encA := by
  refine (ite' (ht.comp (fst encIn encBits)) hl hr).of_enc_eq ?_
  intro x
  cases h : test x.1 <;> simp [h]

private theorem trace_foldlM_eq {ι σ : Type} (xs : List ι) (step : σ → ι → CommandTrace σ)
    (a : σ) (history : List Bool) (events : List CommandEvent) :
    xs.foldl (fun trace x =>
      let out := step trace.2.1 x trace.2.2
      (trace.1 ++ out.1, out.2)) (events, a, history) =
      let out := xs.foldlM step a history
      (events ++ out.1, out.2) := by
  induction xs generalizing a history events with
  | nil =>
    change (events, a, history) = (events ++ [], a, history)
    rw [List.append_nil]
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldlM_cons]
    change _ = (events ++ (CommandTrace.bind (step a x) (xs.foldlM step) history).1,
      (CommandTrace.bind (step a x) (xs.foldlM step) history).2)
    rw [ih]
    simp only [CommandTrace.bind, List.append_assoc]

/-- A monadic fold with bounded event and value growth. The bound can use the initial history
length, while each iteration receives only its remaining suffix. -/
theorem foldlM_withHistory {ι : Type} {encI : ι ↪ List Bool} {par : γ → π} {list : γ → List ι}
    {init : γ → α} {step : π → α → ι → CommandTrace α} {growth : γ × List Bool → ℕ}
    (hp : ComputableInPolyTime par encIn encP)
    (hl : ComputableInPolyTime list encIn (encList encI))
    (hi : ComputableInPolyTime init encIn encA)
    (hs : TracePolyTime (fun x : (π × α) × ι => step x.1.1 x.1.2 x.2)
      (encProd (encProd encP encA) encI) encA)
    (hg : PolyBounded (fun x => (encProd encIn encBits x).length) growth)
    (hstep : ∀ x a i h, i ∈ list x.1 → h.length ≤ x.2.length →
      let out := step (par x.1) a i h
      (encCommandEvents out.1).length ≤ growth x ∧
        (encA out.2.1).length ≤ (encA a).length + growth x ∧ out.2.2.length ≤ h.length) :
    TracePolyTime (fun x => (list x).foldlM (step (par x)) (init x)) encIn encA := by
  let encAcc := encTraceResult encA
  let encStep := encProd (encProd encP encAcc) encI
  have hx := fst (encProd encP encAcc) encI
  have ha := hx.snd'.snd'.fst'
  have hh := hx.snd'.snd'.snd'
  have hj := snd (encProd encP encAcc) encI
  have ho := ComputableInPolyTime.comp hs (((hx.fst'.prod ha).prod hj).prod hh)
  have happend := (listAppend encCommandEvent).comp (hx.snd'.fst'.prod ho.fst')
  let accumulate (p : π) (state : List CommandEvent × α × List Bool) (i : ι) :=
    let out := step p state.2.1 i state.2.2
    (state.1 ++ out.1, out.2)
  have hfoldStep : ComputableInPolyTime
      (fun x : (π × (List CommandEvent × α × List Bool)) × ι => accumulate x.1.1 x.1.2 x.2)
      encStep encAcc := happend.prod ho.snd'
  have harg := fst encIn encBits
  have hhistory := snd encIn encBits
  have hinit := (const (encOut := encCommandEvents) []).prod ((hi.comp harg).prod hhistory)
  let maxSize (x : γ × List Bool) := (encAcc ([], init x.1, x.2)).length
  let invariant (x : γ × List Bool) (consumed : List ι)
      (state : List CommandEvent × α × List Bool) :=
    state.2.2.length ≤ x.2.length ∧
      (encAcc state).length ≤ maxSize x + consumed.length * (4 * growth x)
  have hpoly : PolyBounded (fun x : γ × List Bool => ((encProd encIn encBits) x).length)
      (fun x => maxSize x + (encList encI (list x.1)).length * (4 * growth x)) :=
    hinit.polyBounded_length.add ((hl.comp harg).polyBounded_length.mul ((PolyBounded.const 4).mul hg))
  have hfold := (foldlWith_spec (step := accumulate) (hp.comp harg) (hl.comp harg) hinit hfoldStep
    invariant ?_ ?_ hpoly ?_).1
  · refine hfold.of_enc_eq fun x => congrArg encAcc ?_
    simpa only [Function.comp_apply, List.nil_append] using
      (trace_foldlM_eq (list x.1) (step (par x.1)) (init x.1) x.2 []).symm
  · intro x
    refine ⟨le_rfl, ?_⟩
    change maxSize x ≤ maxSize x + [].length * (4 * growth x)
    omega
  · intro x consumed state i hprefix hInv
    obtain ⟨hRest, hPrev⟩ := hInv
    have hi' : i ∈ list x.1 := hprefix.subset (by simp)
    have ⟨he, ha, hh⟩ := hstep x state.2.1 i state.2.2 hi' hRest
    refine ⟨hh.trans hRest, ?_⟩
    have hNow : (encAcc (accumulate (par x.1) state i)).length ≤
        (encAcc state).length + 4 * growth x := by
      simp only [accumulate, encAcc, encTraceResult, length_encProd, encBits_apply, encCommandEvents,
        Cslib.Encoding.encList_append, List.length_append] at *
      omega
    exact hNow.trans (by
      simp only [List.length_append, List.length_singleton, Nat.add_mul,
        Nat.one_mul]
      omega)
  · intro x consumed state hprefix hInv
    have hlen := hprefix.length_le.trans
      (SizedListEncoding.length_le (encA := encI) (encL := encList encI) (list x.1))
    exact hInv.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _)

theorem foldlM {ι : Type} {encI : ι ↪ List Bool} {par : γ → π} {list : γ → List ι}
    {init : γ → α} {step : π → α → ι → CommandTrace α} {growth : γ → ℕ}
    (hp : ComputableInPolyTime par encIn encP)
    (hl : ComputableInPolyTime list encIn (encList encI))
    (hi : ComputableInPolyTime init encIn encA)
    (hs : TracePolyTime (fun x : (π × α) × ι => step x.1.1 x.1.2 x.2)
      (encProd (encProd encP encA) encI) encA)
    (hg : PolyBounded (fun x => (encIn x).length) growth)
    (hstep : ∀ x a i h, i ∈ list x →
      let out := step (par x) a i h
      (encCommandEvents out.1).length ≤ growth x ∧
        (encA out.2.1).length ≤ (encA a).length + growth x ∧ out.2.2.length ≤ h.length) :
    TracePolyTime (fun x => (list x).foldlM (step (par x)) (init x)) encIn encA :=
  foldlM_withHistory (step := step) hp hl hi hs (hg.comp (fst encIn encBits).polyBounded_length)
    (fun x a i h hi _ => hstep x.1 a i h hi)

end TracePolyTime

end LevelledHE.Lib.GSetupAlt
end
