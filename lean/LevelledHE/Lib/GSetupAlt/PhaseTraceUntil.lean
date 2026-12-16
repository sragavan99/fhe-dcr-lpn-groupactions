module

public import LevelledHE.Lib.GSetupAlt.PhaseTraceLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime

namespace CommandTrace

variable {ι α β : Type}

/-- Process the list from left to right until a step returns the final result. -/
def foldUntil (xs : List ι) (step : α → ι → CommandTrace (α ⊕ β)) (finish : α → β)
    (init : α) : CommandTrace β :=
  xs.foldr (fun i later a => step a i >>= fun s => s.elim later Pure.pure)
    (fun a => Pure.pure (finish a)) init

theorem foldUntil_nil (step : α → ι → CommandTrace (α ⊕ β)) (finish : α → β) (init : α) :
    foldUntil [] step finish init = Pure.pure (finish init) := rfl

theorem foldUntil_cons (i : ι) (is : List ι) (step : α → ι → CommandTrace (α ⊕ β))
    (finish : α → β) (init : α) :
    foldUntil (i :: is) step finish init =
      (step init i >>= fun state => state.elim (foldUntil is step finish) Pure.pure) := rfl

theorem foldUntil_eq_foldlM (xs : List ι) (step : α → ι → CommandTrace (α ⊕ β))
    (finish : α → β) (init : α) :
    foldUntil xs step finish init =
      Sum.elim finish id <$> xs.foldlM
        (fun state i => state.elim (fun a => step a i) (fun b => Pure.pure (.inr b))) (.inl init) := by
  let advance (state : α ⊕ β) (i : ι) :=
    state.elim (fun a => step a i) (fun b => Pure.pure (.inr b))
  have halt (ys : List ι) (b : β) : ys.foldlM advance (.inr b) = Pure.pure (.inr b) := by
    induction ys with
    | nil => rfl
    | cons j ys ih => simpa only [List.foldlM_cons, advance, Sum.elim_inr, pure_bind] using ih
  induction xs generalizing init with
  | nil => rfl
  | cons i xs ih =>
    rw [foldUntil_cons, List.foldlM_cons, map_bind]
    change (step init i >>= _) = (step init i >>= _)
    congr 1
    funext state
    cases state with
    | inl a => exact ih a
    | inr b =>
      change (Pure.pure b : CommandTrace β) = _ <$> xs.foldlM advance (.inr b)
      rw [halt, map_pure]
      rfl

theorem Remaining.foldUntil {step : α → ι → CommandTrace (α ⊕ β)}
    (hs : ∀ a i, Remaining (step a i)) (xs : List ι) (finish : α → β) (init : α) :
    Remaining (foldUntil xs step finish init) := by
  induction xs generalizing init with
  | nil => exact remaining_pure _
  | cons i xs ih =>
    rw [foldUntil_cons]
    refine (hs init i).bind ?_
    intro s
    cases s with
    | inl a => exact ih a
    | inr b => exact remaining_pure b

end CommandTrace

namespace TracePolyTime

variable {α β γ δ ι π : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
  {encD : δ ↪ List Bool} {encI : ι ↪ List Bool} {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}

theorem sumElim {o : γ → α ⊕ β} {left : γ × α → CommandTrace δ}
    {right : γ × β → CommandTrace δ}
    (ho : ComputableInPolyTime o encIn (encSum encA encB))
    (hl : TracePolyTime left (encProd encIn encA) encD)
    (hr : TracePolyTime right (encProd encIn encB) encD) :
    TracePolyTime (fun x => (o x).elim (fun a => left (x, a)) (fun b => right (x, b))) encIn encD := by
  let encHist := encProd encIn encBits
  have ha := fst encHist encA
  have hb := fst encHist encB
  let l (x : γ × List Bool) (a : α) := left (x.1, a) x.2
  let r (x : γ × List Bool) (b : β) := right (x.1, b) x.2
  have hl' : ComputableInPolyTime (fun x : (γ × List Bool) × α => l x.1 x.2)
      (encProd encHist encA) (encTraceResult encD) :=
    ComputableInPolyTime.comp hl ((ha.fst'.prod (snd encHist encA)).prod ha.snd')
  have hr' : ComputableInPolyTime (fun x : (γ × List Bool) × β => r x.1 x.2)
      (encProd encHist encB) (encTraceResult encD) :=
    ComputableInPolyTime.comp hr ((hb.fst'.prod (snd encHist encB)).prod hb.snd')
  have h := ComputableInPolyTime.sumElimWithInput (left := l) (right := r)
    (ho.comp (fst encIn encBits)) hl' hr'
  refine h.of_enc_eq ?_
  intro x
  simp only [Function.comp_apply]
  cases o x.1 <;> rfl

theorem foldUntil {par : γ → π} {list : γ → List ι} {init : γ → α}
    {step : π → α → ι → CommandTrace (α ⊕ β)} {finish : α → β}
    {growth : γ × List Bool → ℕ}
    (hp : ComputableInPolyTime par encIn encP)
    (hl : ComputableInPolyTime list encIn (encList encI))
    (hi : ComputableInPolyTime init encIn encA)
    (hs : TracePolyTime (fun x : (π × α) × ι => step x.1.1 x.1.2 x.2)
      (encProd (encProd encP encA) encI) (encSum encA encB))
    (hf : ComputableInPolyTime finish encA encB)
    (hg : PolyBounded (fun x => (encProd encIn encBits x).length) growth)
    (hstep : ∀ x a i h, i ∈ list x.1 → h.length ≤ x.2.length →
      let out := step (par x.1) a i h
      (encCommandEvents out.1).length ≤ growth x ∧
        (encSum encA encB out.2.1).length ≤ (encA a).length + 1 + growth x ∧
        out.2.2.length ≤ h.length) :
    TracePolyTime (fun x => CommandTrace.foldUntil (list x) (step (par x)) finish (init x))
      encIn encB := by
  let encState := encSum encA encB
  let encArg := encProd (encProd encP encState) encI
  let advance (p : π) (s : α ⊕ β) (i : ι) :=
    s.elim (fun a => step p a i) (fun b => Pure.pure (.inr b))
  have hleft := fst encArg encA
  have hright := snd encArg encB
  have hstep' : TracePolyTime (fun x : (π × (α ⊕ β)) × ι => advance x.1.1 x.1.2 x.2)
      encArg encState :=
    TracePolyTime.sumElim (fst (encProd encP encState) encI |>.snd')
      (hs.comp ((hleft.fst'.fst'.prod (snd encArg encA)).prod hleft.snd'))
      (TracePolyTime.pure ((sumInr encA encB).comp hright))
  have hinit := (sumInl encA encB).comp hi
  have hfold := foldlM_withHistory (step := advance) hp hl hinit hstep' hg (by
    intro x state i h hi hh
    cases state with
    | inl a =>
      simpa only [advance, Sum.elim_inl, Cslib.Encoding.encSum_inl, List.length_cons, Nat.add_comm] using
        hstep x a i h hi hh
    | inr b => simp [advance, Pure.pure, CommandTrace.pure])
  exact (hfold.map' (ComputableInPolyTime.sumElim hf id')).of_eq fun _ =>
    CommandTrace.foldUntil_eq_foldlM _ _ _ _

end TracePolyTime

end LevelledHE.Lib.GSetupAlt
end
