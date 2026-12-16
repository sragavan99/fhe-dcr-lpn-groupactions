module

public import LevelledHE.Defs.G.LevelledEval
public import LevelledHE.Lib.GInfra.Composition

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open Cslib.Probability Cslib.Quantum
open G
open P2 (Density QWord)

variable {b width n m : ℕ} {α β δ : Type}

/-- The procedure tree realizes ordinary sequential composition. -/
instance lawfulProgramMonad (b width n : ℕ) : LawfulMonad (P2.Program b width n) := by
  refine LawfulMonad.mk' _ ?_ (fun _ _ => rfl) ?_
  · intro α prog
    change prog.bind P2.Program.done = prog
    induction prog with
    | done => rfl
    | gate g valid next ih => rw [P2.Program.bind, ih]
    | measure wire next ih => exact congrArg (P2.Program.measure wire) (funext ih)
    | primitive code wires next ih => exact congrArg (P2.Program.primitive code wires) (funext ih)
  · intro α β γ prog f g
    change (prog.bind f).bind g = prog.bind (fun a => (f a).bind g)
    induction prog with
    | done => rfl
    | gate code valid next ih => simp only [P2.Program.bind, ih]
    | measure wire next ih => exact congrArg (P2.Program.measure wire) (funext ih)
    | primitive code wires next ih => exact congrArg (P2.Program.primitive code wires) (funext ih)

theorem allLeaves_imp {p : P2.Program b width n α} {P Q : α → Prop}
    (h : p.AllLeaves P) (imp : ∀ a, P a → Q a) : p.AllLeaves Q := by
  induction p with
  | done a => exact imp a h
  | gate g valid next ih => exact ih h
  | measure i next ih => exact fun bit => ih bit (h bit)
  | primitive code wires next ih => exact fun bits => ih bits (h bits)

theorem allLeaves_true (p : P2.Program b width n α) : p.AllLeaves (fun _ => True) := by
  induction p with
  | done => trivial
  | gate _ _ _ ih => exact ih
  | measure _ _ ih => exact ih
  | primitive _ _ _ ih => exact ih

theorem allLeaves_bind {p : P2.Program b width n α} {next : α → P2.Program b width n β}
    {P : α → Prop} {Q : β → Prop} (h : p.AllLeaves P) (hNext : ∀ a, P a → (next a).AllLeaves Q) :
    (p.bind next).AllLeaves Q := by
  induction p with
  | done a => exact hNext a h
  | gate g valid next ih => exact ih h
  | measure i next ih => exact fun bit => ih bit (h bit)
  | primitive code wires next ih => exact fun bits => ih bits (h bits)

theorem allLeaves_map {p : P2.Program b width n α} (f : α → β)
    {Q : β → Prop} (h : p.AllLeaves (Q ∘ f)) : (f <$> p).AllLeaves Q :=
  allLeaves_bind h (fun _ ha => ha)

theorem allLeaves_recordOutcomes {p : P2.Program b width n α} {Q : α → Prop}
    (h : p.AllLeaves Q) : (P2.Program.recordOutcomes p).AllLeaves (Q ∘ Prod.snd) := by
  induction p with
  | done a => exact h
  | gate g valid next ih => exact ih h
  | measure i next ih =>
    intro bit
    exact allLeaves_map _ (ih bit (h bit))
  | primitive code wires next ih =>
    intro bits
    exact allLeaves_map _ (ih bits (h bits))

theorem allLeaves_mapM_length (f : α → P2.Program b width n β) (xs : List α) :
    (xs.mapM f).AllLeaves (fun ys => ys.length = xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply allLeaves_bind (allLeaves_true (f x))
    intro head _
    apply allLeaves_bind ih
    intro tail htail
    exact congrArg Nat.succ htail

theorem allLeaves_foldlM {f : α → β → P2.Program b width n α}
    {inv : ℕ → α → Prop} (hStep : ∀ i a x, inv i a → (f a x).AllLeaves (inv (i + 1)))
    (xs : List β) (i : ℕ) (a : α) (h : inv i a) :
    (xs.foldlM f a).AllLeaves (inv (i + xs.length)) := by
  induction xs generalizing i a with
  | nil =>
    rw [List.foldlM_nil, List.length_nil, Nat.add_zero]
    exact h
  | cons x xs ih =>
    rw [List.foldlM_cons]
    apply allLeaves_bind (hStep i a x h)
    intro a' ha'
    simpa only [List.length_cons, Nat.add_right_comm i, Nat.add_assoc] using ih (i + 1) a' ha'

theorem runJointFrom_map (ideal : Gate (b + width + width)) (schedule : FixedSchedule b width)
    (prog : P2.Program b width n α) (f : α → β) (ρ : Density (QWord n))
    (history record : List Bool) :
    Program.runJointFrom ideal schedule (f <$> prog) ρ history record =
      (Program.runJointFrom ideal schedule prog ρ history record).map
        (fun (history', record', a, post) => (history', record', f a, post)) := by
  change Program.runJointFrom ideal schedule (prog.bind fun a => .done (f a)) ρ history record = _
  rw [Lib.GInfra.runJointFrom_bind, PMF.map]
  rfl

/-- Recording a program's controller outcomes attaches exactly the new suffix of the
controller history. An action subcircuit's private measurement outcomes are already
accounted for by the full record. -/
theorem runJointFrom_recordOutcomes (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) (prog : P2.Program b width n α)
    (h : Program.OnlyAction prog) (ρ : Density (QWord n)) (history record : List Bool) :
    Program.runJointFrom ideal schedule (P2.Program.recordOutcomes prog) ρ history record =
      (Program.runJointFrom ideal schedule prog ρ [] []).map
        (fun (localHistory, localRecord, a, post) =>
          (history ++ localHistory, record ++ localRecord, (localHistory, a), post)) := by
  classical
  induction prog generalizing ρ history record with
  | done a =>
    change PMF.pure (history, record, ([], a), ρ) = _
    simp only [Program.runJointFrom, PMF.pure_map, List.append_nil]
  | gate g valid body ih =>
    simpa only [P2.Program.recordOutcomes, Program.runJointFrom] using ih h _ _ _
  | measure i body ih =>
    simp only [P2.Program.recordOutcomes, Program.runJointFrom, PMF.map_bind]
    refine congrArg ((ρ.measure (fun w => w i)).bind) ?_
    funext result
    obtain ⟨bit, post⟩ := result
    rw [runJointFrom_map, ih bit (h bit)]
    have hprefix := Lib.GInfra.runJointFrom_prefix ideal schedule (body bit) post [] [] [bit] [bit]
    simp only [List.append_nil] at hprefix
    simp only [List.nil_append, hprefix, PMF.map_comp]
    congr 1
    funext result
    rcases result with ⟨tryHistory, tryRecord, a, post'⟩
    simp only [Function.comp_apply, List.append_assoc, List.singleton_append]
  | primitive code wires body ih =>
    cases code with
    | action =>
      simp only [P2.Program.recordOutcomes, Program.runJointFrom, PMF.map_bind,
        List.nil_append]
      congr 1
      funext result
      obtain ⟨implementationRecord, post⟩ := result
      rw [runJointFrom_map, ih Fin.elim0 h]
      have hprefix := Lib.GInfra.runJointFrom_prefix ideal schedule (body Fin.elim0) post
        [] [] [] implementationRecord
      simp only [List.append_nil] at hprefix
      simp only [List.nil_append, hprefix, PMF.map_comp, List.ofFn_zero]
      congr 1
      funext result
      rcases result with ⟨tryHistory, tryRecord, a, post'⟩
      simp only [Function.comp_apply, ← List.append_assoc]
    | fourier => exact False.elim h
    | rotated => exact False.elim h

theorem allLeaves_of_mem_runJointFrom (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) {p : P2.Program b width n α} {Q : α → Prop}
    (h : p.AllLeaves Q) {ρ : Density (QWord n)} {history record : List Bool}
    {r : List Bool × List Bool × α × Density (QWord n)}
    (hr : r ∈ (Program.runJointFrom ideal schedule p ρ history record).support) : Q r.2.2.1 := by
  induction p generalizing ρ history record with
  | done a =>
    have he : r = (history, record, a, ρ) := (PMF.mem_support_pure_iff _ _).mp hr
    rw [he]
    exact h
  | gate g valid next ih => exact ih h hr
  | measure i next ih =>
    obtain ⟨⟨bit, _⟩, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    exact ih bit (h bit) hs
  | primitive code wires next ih =>
    cases code with
    | action =>
      unfold Program.runJointFrom at hr
      obtain ⟨⟨_, _⟩, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
      exact ih Fin.elim0 (h Fin.elim0) hs
    | fourier => exact ih Fin.elim0 (h Fin.elim0) hr
    | rotated => exact ih (fun _ => false) (h (fun _ => false)) hr

end LevelledHE.Lib.GLevelled
end
