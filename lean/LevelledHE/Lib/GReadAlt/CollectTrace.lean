module

public import LevelledHE.Lib.GSetupAlt.PhaseGateTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime Lib.GSetupAlt

namespace TracePolyTime

/-- Branch on an optional value while passing the same history to either continuation. -/
theorem optionElim {γ α β : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {test : γ → Option α} {no : γ → CommandTrace β} {yes : γ × α → CommandTrace β}
    (ht : ComputableInPolyTime test encIn (encSilentOption encA))
    (hn : TracePolyTime no encIn encB) (hy : TracePolyTime yes (encProd encIn encA) encB) :
    TracePolyTime (fun x => (test x).elim (no x) (fun a => yes (x, a))) encIn encB := by
  let encCaptured := encProd encIn encBits
  have hx := fst encCaptured encA
  have hy' : ComputableInPolyTime (fun p : (γ × List Bool) × α => yes (p.1.1, p.2) p.1.2)
      (encProd encCaptured encA) (encTraceResult encB) :=
    ComputableInPolyTime.comp hy ((hx.fst'.prod (snd encCaptured encA)).prod hx.snd')
  refine (optionElimWithInput (body := fun (p : γ × List Bool) a => yes (p.1, a) p.2)
    (ht.comp (fst encIn encBits)) hn hy').of_enc_eq ?_
  intro p
  simp only [Function.comp_apply]
  cases test p.1 <;> rfl

end TracePolyTime

/-- Follow successive optional traces. If one returns no result, stop immediately. -/
def collectTrace {ι α : Type} (xs : List ι) (item : ι → CommandTrace (Option α)) :
    CommandTrace (Option (List α)) :=
  xs.foldr (fun i next => do
    match ← item i with
    | none => pure none
    | some value => Option.map (value :: ·) <$> next) (pure (some []))

private def collectTraceStep {π ι α : Type} (item : π → ι → CommandTrace (Option α))
    (p : π) (prior : Option (List α)) (i : ι) : CommandTrace (Option (List α)) :=
  prior.elim (pure none) (fun history => do
    let value ← item p i
    pure (value.map fun a => history ++ [a]))

private theorem collectTrace_foldlM {π ι α : Type} (list : List ι)
    (item : π → ι → CommandTrace (Option α)) (p : π) (prior : List α) :
    list.foldlM (collectTraceStep item p) (some prior) =
      (fun out => out.map (prior ++ ·)) <$> collectTrace list (item p) := by
  have hzero (xs : List ι) : xs.foldlM (collectTraceStep item p) none = pure none := by
    induction xs with
    | nil => rfl
    | cons i rest ih => rw [List.foldlM_cons, collectTraceStep, Option.elim_none, pure_bind, ih]
  induction list generalizing prior with
  | nil => simp [collectTrace]
  | cons i rest ih =>
    rw [List.foldlM_cons, collectTraceStep, Option.elim_some]
    simp only [collectTrace, List.foldr_cons, ← bind_pure_comp, bind_assoc, pure_bind]
    congr 1
    funext value
    cases value with
    | none => simpa only [Option.map_none, pure_bind] using hzero rest
    | some value =>
      simp only [Option.map_some]
      rw [ih (prior ++ [value])]
      simp only [collectTrace, ← bind_pure_comp, bind_assoc, pure_bind]
      congr 1
      funext result
      cases result <;> simp only [Option.map_none, Option.map_some, List.append_assoc, List.singleton_append]

private theorem collectTraceStep_polyTime {π ι α : Type}
    {encP : π ↪ List Bool} {encI : ι ↪ List Bool} {encA : α ↪ List Bool}
    {item : π → ι → CommandTrace (Option α)}
    (hitem : TracePolyTime (fun x : π × ι => item x.1 x.2) (encProd encP encI) (encSilentOption encA)) :
    TracePolyTime (fun x : (π × Option (List α)) × ι => collectTraceStep item x.1.1 x.1.2 x.2)
      (encProd (encProd encP (encSilentOption (encList encA))) encI) (encSilentOption (encList encA)) := by
  let encListA := encList encA
  let encPrior := encSilentOption encListA
  let encIn := encProd (encProd encP encPrior) encI
  let encPresent := encProd encIn encListA
  have hx := fst (encProd encP encPrior) encI
  have hprior := hx.snd'
  have hs : ComputableInPolyTime (fun x : ((π × Option (List α)) × ι) × List α => (x.1.1.1, x.1.2))
      encPresent (encProd encP encI) := (hx.fst'.prod (snd (encProd encP encPrior) encI)).comp
        (fst encIn encListA)
  have ht := hitem.comp hs
  have hbefore := (snd encIn encListA).comp (fst encPresent (encSilentOption encA))
  have hnext := snd encPresent (encSilentOption encA)
  let encAfter := encProd encPresent (encSilentOption encA)
  have happend : ComputableInPolyTime (fun y : ((((π × Option (List α)) × ι) × List α) × Option α) × α =>
      y.1.1.2 ++ [y.2]) (encProd encAfter encA) encListA :=
    (listAppend encA).comp
      ((hbefore.comp (fst encAfter encA)).prod ((cons encA).comp ((snd encAfter encA).prod (const []))))
  have hupdate := optionMapWithInput (f := fun (x : (((π × Option (List α)) × ι) × List α) × Option α)
    a => x.1.2 ++ [a]) hnext happend
  have hstep : TracePolyTime (fun x : ((π × Option (List α)) × ι) × List α => do
      let value ← item x.1.1.1 x.1.2
      pure (value.map fun a => x.2 ++ [a])) encPresent encPrior :=
    ht.bind (TracePolyTime.pure hupdate)
  unfold collectTraceStep
  exact TracePolyTime.optionElim hprior (TracePolyTime.pure (const none)) hstep

/-- The collector is polynomial-time when each item has bounded event and payload encodings. -/
theorem collectTrace_polyTime {γ π ι α : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {encI : ι ↪ List Bool} {encA : α ↪ List Bool}
    {par : γ → π} {list : γ → List ι} {item : π → ι → CommandTrace (Option α)}
    {growth : γ → ℕ}
    (hp : ComputableInPolyTime par encIn encP)
    (hl : ComputableInPolyTime list encIn (encList encI))
    (hi : TracePolyTime (fun x : π × ι => item x.1 x.2) (encProd encP encI) (encSilentOption encA))
    (hb : PolyBounded (fun x => (encIn x).length) growth)
    (hitem : ∀ x i h, i ∈ list x →
      let t := item (par x) i h
      (encCommandEvents t.1).length ≤ growth x ∧
      (∀ a, t.2.1 = some a → (encA a).length ≤ growth x) ∧ t.2.2.length ≤ h.length) :
    TracePolyTime (fun x => collectTrace (list x) (item (par x))) encIn (encSilentOption (encList encA)) := by
  let encAList := encList encA
  let encAcc := encSilentOption encAList
  have hg : PolyBounded (fun x => (encIn x).length) (fun x => 2 * growth x + 1) :=
    ((PolyBounded.const 2).mul hb).add (PolyBounded.const 1)
  have ht := TracePolyTime.foldlM hp hl (const (some [])) (collectTraceStep_polyTime hi) hg (by
    intro x prior i history hx
    cases prior with
    | none => exact ⟨Nat.zero_le _, Nat.le_add_right _ _, le_rfl⟩
    | some prior =>
      let out := item (par x) i history
      obtain ⟨he, ha, hh⟩ := hitem x i history hx
      change (encCommandEvents (out.1 ++ [])).length ≤ _ ∧
        (encAcc (out.2.1.map fun a => prior ++ [a])).length ≤ _ ∧ out.2.2.length ≤ history.length
      rw [List.append_nil]
      refine ⟨he.trans (by omega), ?_, hh⟩
      cases hres : out.2.1 with
      | none => exact Nat.zero_le _
      | some a =>
        have hlen : (encA a).length ≤ growth x := ha a hres
        change (encAcc (some (prior ++ [a]))).length ≤ (encAcc (some prior)).length + (2 * growth x + 1)
        simp only [encAcc, encSilentOption_some, List.length_cons, encAList,
          Cslib.Encoding.encList_append, List.length_append, Cslib.Encoding.length_encList,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil]
        omega)
  refine ht.of_enc_eq ?_
  intro p
  have he := congrFun (collectTrace_foldlM (list p.1) item (par p.1) []) p.2
  have hId : (fun out : Option (List α) => out.map (fun w => w)) = id := by
    funext out
    cases out <;> rfl
  simpa only [List.nil_append, hId, id_map] using congrArg (encTraceResult encAcc) he.symm

theorem collectTrace_cons {ι α : Type} (i : ι) (rest : List ι) (item : ι → CommandTrace (Option α)) :
    collectTrace (i :: rest) item = (do
      match ← item i with
      | none => pure none
      | some value => Option.map (value :: ·) <$> collectTrace rest item) := rfl

/-- A trace collector appends at most the sum of the command budgets of its items. Each successful
payload contributes its framed length to the output. -/
theorem collectTrace_bounds {ι α : Type} (xs : List ι) (item : ι → CommandTrace (Option α))
    (encA : α ↪ List Bool) (events payload : ℕ)
    (hitem : ∀ i ∈ xs, ∀ history,
      let t := item i history
      (encCommandEvents t.1).length ≤ events ∧
      (∀ a, t.2.1 = some a → (encA a).length ≤ payload) ∧ t.2.2.length ≤ history.length)
    (h : List Bool) :
    let t := collectTrace xs item h
    (encCommandEvents t.1).length ≤ xs.length * events ∧
    (∀ out, t.2.1 = some out → (encList encA out).length ≤ xs.length * (2 * payload + 1)) ∧
    t.2.2.length ≤ h.length := by
  induction xs generalizing h with
  | nil =>
    simp only [collectTrace, List.foldr_nil, pure, CommandTrace.pure, Cslib.Encoding.encList_nil,
      List.length_nil, Nat.zero_mul, le_refl, true_and, Option.some.injEq]
    exact ⟨fun out hout => hout ▸ Nat.le_refl 0, trivial⟩
  | cons i rest ih =>
    let r := item i h
    let t := collectTrace rest item r.2.2
    have hr := hitem i (List.mem_cons_self ..) h
    have ht := ih (fun j hj => hitem j (List.mem_cons_of_mem _ hj)) r.2.2
    let next : Option α → CommandTrace (Option (List α)) := fun x => match x with
      | none => pure none
      | some value => Option.map (value :: ·) <$> collectTrace rest item
    let u := next r.2.1 r.2.2
    have hstep : collectTrace (i :: rest) item h = (r.1 ++ u.1, u.2.1, u.2.2) := rfl
    change (encCommandEvents (collectTrace (i :: rest) item h).1).length ≤ _ ∧ _
    rw [hstep]
    cases hv : r.2.1 with
    | none =>
      have hu : u = ([], none, r.2.2) := by dsimp only [u]; rw [hv]; rfl
      rw [hu]
      simp only [List.append_nil, List.length_cons, Nat.succ_mul]
      refine ⟨hr.1.trans (Nat.le_add_left _ _), ?_, hr.2.2⟩
      intro out heq
      cases heq
    | some value =>
      have hu : u = (t.1, t.2.1.map (value :: ·), t.2.2) := by
        dsimp only [u]
        rw [hv]
        change (t.1 ++ [], t.2.1.map (value :: ·), t.2.2) = _
        rw [List.append_nil]
      rw [hu]
      simp only [Cslib.Encoding.encList_append, List.length_append, List.length_cons, Nat.succ_mul]
      refine ⟨(Nat.add_le_add hr.1 ht.1).trans_eq (Nat.add_comm _ _), ?_, ht.2.2.trans hr.2.2⟩
      intro out ho
      cases hlist : t.2.1 with
      | none => simp only [hlist, Option.map_none, reduceCtorEq] at ho
      | some values =>
        have he : value :: values = out := by simpa only [hlist, Option.map_some, Option.some.injEq] using ho
        subst out
        have hs := ht.2.1 values hlist
        have hx := hr.2.1 value hv
        rw [← List.singleton_append, Cslib.Encoding.encList_append, List.length_append]
        have hsingle : (encList encA [value]).length = 2 * (encA value).length + 1 := by
          simp
        rw [hsingle]
        have hx' : 2 * (encA value).length + 1 ≤ 2 * payload + 1 := by omega
        simpa only [Nat.zero_mul, Nat.zero_add, two_mul] using (Nat.add_le_add hx' hs).trans_eq (Nat.add_comm _ _)

end LevelledHE.Lib.GReadAlt

end
