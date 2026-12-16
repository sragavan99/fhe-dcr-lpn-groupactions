module

public import LevelledHE.Lib.GSetupAlt.PhaseGateTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime

namespace CommandTrace

variable {α β ι : Type}

/-- A trace only consumes recorded outcomes. -/
def Remaining (t : CommandTrace α) : Prop :=
  ∀ history, (t history).2.2.length ≤ history.length

theorem remaining_pure (a : α) : Remaining (CommandTrace.pure a) := fun _ => le_rfl

theorem remaining_emit (word : List Bool) : Remaining (emit word) := fun _ => le_rfl

theorem remaining_read (word : List Bool) : Remaining (read word) := fun _ => by simp [read]

theorem remaining_emitEvents (events : List CommandEvent) (count : ℕ) :
    Remaining (emitEvents events count) := fun _ => by simp [emitEvents]

theorem Remaining.bind {t : CommandTrace α} {f : α → CommandTrace β}
    (ht : Remaining t) (hf : ∀ a, Remaining (f a)) : Remaining (t.bind f) :=
  fun h => (hf _ _).trans (ht h)

theorem Remaining.map {t : CommandTrace α} {f : α → β} (ht : Remaining t) :
    Remaining (f <$> t) := ht.bind (fun _ => remaining_pure _)

theorem Remaining.foldlM {step : α → ι → CommandTrace α}
    (hs : ∀ a i, Remaining (step a i)) (xs : List ι) (init : α) :
    Remaining (xs.foldlM step init) := by
  induction xs generalizing init with
  | nil => exact remaining_pure _
  | cons i xs ih => exact (hs init i).bind ih

theorem Remaining.mapM {f : ι → CommandTrace α}
    (hf : ∀ i, Remaining (f i)) (xs : List ι) : Remaining (xs.mapM f) := by
  induction xs with
  | nil => exact remaining_pure _
  | cons i xs ih =>
    rw [List.mapM_cons]
    exact (hf i).bind (fun _ => ih.map)

theorem Remaining.ite {p : Prop} [Decidable p] {left right : CommandTrace α}
    (hl : Remaining left) (hr : Remaining right) : Remaining (if p then left else right) := by
  split <;> assumption

/-- Run attempts until the first success. -/
def firstSuccess (xs : List ι) (attempt : ι → CommandTrace (Option α)) : CommandTrace (Option α) :=
  xs.foldr (fun i later => attempt i >>= fun result => if result.isSome then Pure.pure result else later)
    (Pure.pure none)

theorem firstSuccess_eq_foldlM (xs : List ι) (attempt : ι → CommandTrace (Option α)) :
    firstSuccess xs attempt =
      xs.foldlM (fun result i => if result.isSome then Pure.pure result else attempt i) none := by
  have hstop (a : α) (ys : List ι) :
      ys.foldlM (fun result i => if result.isSome then Pure.pure result else attempt i) (some a) =
        Pure.pure (some a) := by
    induction ys with
    | nil => rfl
    | cons i ys ih => simp only [List.foldlM_cons, Option.isSome_some, ite_true, pure_bind, ih]
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold firstSuccess at *
    simp only [List.foldr_cons, List.foldlM_cons, ih]
    change (attempt i >>= fun result => if result.isSome then Pure.pure result else _) =
      (attempt i >>= fun result => _)
    congr
    funext result
    cases result with
    | none => rfl
    | some a => exact (hstop a xs).symm

theorem Remaining.firstSuccess {attempt : ι → CommandTrace (Option α)}
    (h : ∀ i, Remaining (attempt i)) (xs : List ι) : Remaining (firstSuccess xs attempt) := by
  rw [firstSuccess_eq_foldlM]
  exact Remaining.foldlM (fun a i => Remaining.ite (remaining_pure a) (h i)) xs none

end CommandTrace

namespace TracePolyTime

variable {α β γ ι π : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
  {encI : ι ↪ List Bool} {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}

theorem of_eq {f g : γ → CommandTrace α} (hf : TracePolyTime f encIn encA)
    (heq : ∀ x, g x = f x) : TracePolyTime g encIn encA := by
  have he : g = f := funext heq
  rwa [he]

theorem map' {f : γ → CommandTrace α} {out : α → β}
    (hf : TracePolyTime f encIn encA) (ho : ComputableInPolyTime out encA encB) :
    TracePolyTime (fun x => out <$> f x) encIn encB :=
  hf.map ho

/-- Run the next trace on the original context and the first trace's value. -/
theorem bindContext {f : γ → CommandTrace α} {g : γ × α → CommandTrace β}
    (hf : TracePolyTime f encIn encA) (hg : TracePolyTime g (encProd encIn encA) encB) :
    TracePolyTime (fun x => f x >>= fun a => g (x, a)) encIn encB :=
  hf.bind (body := fun x a => g (x, a)) hg

theorem optionElim {o : γ → Option α} {none : γ → CommandTrace β}
    {some : γ × α → CommandTrace β}
    (ho : ComputableInPolyTime o encIn (encOption encA))
    (hn : TracePolyTime none encIn encB)
    (hs : TracePolyTime some (encProd encIn encA) encB) :
    TracePolyTime (fun x => (o x).elim (none x) (fun a => some (x, a))) encIn encB := by
  let encHistory := encProd encIn encBits
  have hx := fst encHistory encA
  have ha := snd encHistory encA
  let body (x : γ × List Bool) (a : α) := some (x.1, a) x.2
  have hsome : ComputableInPolyTime (fun x : (γ × List Bool) × α => body x.1 x.2)
      (encProd encHistory encA) (encTraceResult encB) :=
    ComputableInPolyTime.comp hs ((hx.fst'.prod ha).prod hx.snd')
  have h := ComputableInPolyTime.optionElimWithInput (body := body)
    (ho.comp (fst encIn encBits)) hn hsome
  refine h.of_enc_eq ?_
  intro x
  simp only [Function.comp_apply]
  cases o x.1 <;> rfl


/-- Derive a uniform size bound for an effectful step from its machine certificate, when its
arguments are a captured parameter, a loop element, and a suffix of the original history. -/
theorem exists_step_bound {par : γ → π} {list : γ → List ι} {step : π → ι → CommandTrace α}
    (hp : ComputableInPolyTime par encIn encP)
    (hl : ComputableInPolyTime list encIn (encList encI))
    (hs : TracePolyTime (fun p : π × ι => step p.1 p.2) (encProd encP encI) encA) :
    ∃ bound : γ × List Bool → ℕ, PolyBounded (fun x => (encProd encIn encBits x).length) bound ∧
      ∀ x i h, i ∈ list x.1 → h.length ≤ x.2.length →
        (encCommandEvents (step (par x.1) i h).1).length ≤ bound x ∧
          (encA (step (par x.1) i h).2.1).length ≤ bound x := by
  obtain ⟨c, d, hd⟩ := hs.polyBounded_length.exists_le
  let encData := encProd encIn encBits
  let size (x : γ × List Bool) :=
    2 * (2 * (encP (par x.1)).length + (encList encI (list x.1)).length + 1) + x.2.length + 1
  refine ⟨fun x => c * (size x + 1) ^ d, ?_, ?_⟩
  · have hpar := (hp.comp (fst encIn encBits)).polyBounded_length
    have hlist := (hl.comp (fst encIn encBits)).polyBounded_length
    have hhistory : PolyBounded (fun x => (encData x).length) (fun x => x.2.length) :=
      (snd encIn encBits).polyBounded_length
    have hs := (((PolyBounded.const 2).mul (((PolyBounded.const 2).mul hpar).add hlist |>.add
      (PolyBounded.const 1))).add hhistory).add (PolyBounded.const 1)
    exact (PolyBounded.const c).mul ((hs.add (PolyBounded.const 1)).pow d)
  · intro x i h hi hh
    have hs' := hd ((par x.1, i), h)
    have hi' := length_le_encList_of_mem encI hi
    have hinput : (encProd (encProd encP encI) encBits ((par x.1, i), h)).length ≤ size x := by
      simp only [size, Cslib.Encoding.length_encProd, encBits_apply]
      omega
    have hfull := hs'.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hinput) d))
    change (encTraceResult encA (step (par x.1) i h)).length ≤ c * (size x + 1) ^ d at hfull
    change _ ≤ c * (size x + 1) ^ d ∧ _ ≤ c * (size x + 1) ^ d
    simp only [encTraceResult, Cslib.Encoding.length_encProd, encBits_apply] at hfull
    exact ⟨by omega, by omega⟩

/-- Map an effectful step over a computed list in chronological order. -/
theorem mapM {par : γ → π} {list : γ → List ι} {step : π → ι → CommandTrace α}
    (hp : ComputableInPolyTime par encIn encP)
    (hl : ComputableInPolyTime list encIn (encList encI))
    (hs : TracePolyTime (fun p : π × ι => step p.1 p.2) (encProd encP encI) encA)
    (hr : ∀ p i, CommandTrace.Remaining (step p i)) :
    TracePolyTime (fun x => (list x).mapM (step (par x))) encIn (encList encA) := by
  let encValues := encList encA
  obtain ⟨size, hg, hresult⟩ := exists_step_bound hp hl hs
  let collect (p : π) (acc : List α) (i : ι) : CommandTrace (List α) :=
    (fun a => a :: acc) <$> step p i
  have ha := fst (encProd encP encValues) encI
  have hi := snd (encProd encP encValues) encI
  have hcollect : TracePolyTime (fun x : (π × List α) × ι => collect x.1.1 x.1.2 x.2)
      (encProd (encProd encP encValues) encI) encValues := by
    refine (hs.comp (ha.fst'.prod hi)).bind ?_
    have hx := fst (encProd (encProd encP encValues) encI) encA
    exact TracePolyTime.pure ((cons encA).comp ((snd _ _).prod hx.fst'.snd'))
  have hfold := foldlM_withHistory (step := collect) hp hl (const [] (encOut := encValues)) hcollect
    (growth := fun x => 2 * size x + 1) (((PolyBounded.const 2).mul hg).add (PolyBounded.const 1))
    (by
      intro x a i h hi hh
      obtain ⟨he, ha⟩ := hresult x i h hi hh
      refine ⟨?_, ?_, hr _ _ _⟩
      · change (encCommandEvents ((step (par x.1) i h).1 ++ [])).length ≤ _
        rw [List.append_nil]
        omega
      · change (encValues ((step (par x.1) i h).2.1 :: a)).length ≤ _
        simp only [encValues, Cslib.Encoding.encList_cons, List.length_append, Cslib.Encoding.length_delimit]
        omega)
  exact (hfold.map' (listReverse encA)).of_eq fun _ => List.mapM_eq_reverse_foldlM_cons

theorem firstSuccess {par : γ → π} {list : γ → List ι} {step : π → ι → CommandTrace (Option α)}
    (hp : ComputableInPolyTime par encIn encP)
    (hl : ComputableInPolyTime list encIn (encList encI))
    (hs : TracePolyTime (fun p : π × ι => step p.1 p.2) (encProd encP encI) (encOption encA))
    (hr : ∀ p i, CommandTrace.Remaining (step p i)) :
    TracePolyTime (fun x => CommandTrace.firstSuccess (list x) (step (par x))) encIn (encOption encA) := by
  let encResult := encOption encA
  obtain ⟨size, hg, hresult⟩ := exists_step_bound hp hl hs
  let run (p : π) (prev : Option α) (i : ι) : CommandTrace (Option α) :=
    if prev.isSome then Pure.pure prev else step p i
  have hp' := fst (encProd encP encResult) encI
  have hi' := snd (encProd encP encResult) encI
  have hs' : TracePolyTime (fun x : (π × Option α) × ι => run x.1.1 x.1.2 x.2)
      (encProd (encProd encP encResult) encI) encResult :=
    TracePolyTime.ite (optionIsSome hp'.snd') (TracePolyTime.pure hp'.snd')
      (hs.comp (hp'.fst'.prod hi'))
  refine (foldlM_withHistory (step := run) hp hl (const none (encOut := encResult)) hs' hg
    ?_).of_eq fun _ => CommandTrace.firstSuccess_eq_foldlM _ _
  intro x a i h hi hh
  by_cases ha : a.isSome = true
  · simp [run, ha, Pure.pure, CommandTrace.pure]
  · obtain ⟨he, hv⟩ := hresult x i h hi hh
    simp only [run, ite_eq_right ha]
    exact ⟨he, hv.trans (Nat.le_add_left ..), hr _ _ _⟩

end TracePolyTime

end LevelledHE.Lib.GSetupAlt
end
