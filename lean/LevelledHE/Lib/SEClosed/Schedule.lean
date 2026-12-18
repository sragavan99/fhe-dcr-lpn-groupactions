module

public import LevelledHE.Defs.SE.Closed
import Mathlib.Data.List.Induction

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib.Circuits

abbrev ClosedScheduleEntry {m : ℕ} (C : SE.SchemeCircuit m) :=
  Fin C.size × NodeType × List (Wire m C.size)

private def neededStep {m : ℕ} (C : SE.SchemeCircuit m)
    (g : Fin C.size) (ws : List (Wire m C.size)) : List (Wire m C.size) :=
  if Wire.gate g ∈ ws then List.ofFn (C.program.lines g).wires ++ ws else ws

private def neededWires {m : ℕ} (C : SE.SchemeCircuit m) : List (Wire m C.size) :=
  (List.finRange C.size).foldr (neededStep C) [C.outputs 0]

private def scheduleEntry {m : ℕ} (C : SE.SchemeCircuit m) (g : Fin C.size) : Option (ClosedScheduleEntry C) :=
  if Wire.gate g ∈ neededWires C then
    match C.program.lines g with
    | ⟨.nand, wires⟩ => some (g, .nand, [wires 0, wires 1])
    | ⟨.ident, wires⟩ => some (g, .ident, [wires 0])
    | ⟨.const _, _⟩ => none
  else none

private theorem schedule_eq {m : ℕ} (C : SE.SchemeCircuit m) :
    SE.closedSchedule C = (List.finRange C.size).filterMap (scheduleEntry C) := rfl

private theorem mem_neededStep {m : ℕ} (C : SE.SchemeCircuit m) (g : Fin C.size)
    {ws : List (Wire m C.size)} {w : Wire m C.size} (hw : w ∈ ws) :
    w ∈ neededStep C g ws := by
  unfold neededStep
  split
  · exact List.mem_append_right _ hw
  · exact hw

private theorem mem_needed_foldr {m : ℕ} (C : SE.SchemeCircuit m) (gs : List (Fin C.size))
    {ws : List (Wire m C.size)} {w : Wire m C.size} (hw : w ∈ ws) :
    w ∈ gs.foldr (neededStep C) ws := by
  induction gs with
  | nil => exact hw
  | cons g gs ih => exact mem_neededStep C g ih

private theorem earlier_step_not_add_gate {m : ℕ} (C : SE.SchemeCircuit m)
    {a g : Fin C.size} (ha : a ≤ g) {ws : List (Wire m C.size)}
    (h : .gate g ∈ neededStep C a ws) : .gate g ∈ ws := by
  unfold neededStep at h
  split at h
  · rcases List.mem_append.mp h with hw | hw
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hw
      exact False.elim ((not_lt_of_ge ha) (C.program.lt_of_lines_wires_eq_gate a i g hi))
    · exact hw
  · exact h

private theorem earlier_foldr_not_add_gate {m : ℕ} (C : SE.SchemeCircuit m)
    (gs : List (Fin C.size)) {g : Fin C.size} (hg : ∀ a ∈ gs, a ≤ g)
    {ws : List (Wire m C.size)} (hw : .gate g ∈ gs.foldr (neededStep C) ws) : .gate g ∈ ws := by
  induction gs with
  | nil => exact hw
  | cons a gs ih =>
    exact ih (fun i hi => hg i (List.mem_cons_of_mem _ hi))
      (earlier_step_not_add_gate C (hg a List.mem_cons_self) hw)

private theorem mem_neededWires_operand {m : ℕ} (C : SE.SchemeCircuit m)
    (g : Fin C.size) (hg : .gate g ∈ neededWires C)
    (i : Fin (SE.schemeSignature.Arity (C.program.lines g).op)) :
    (C.program.lines g).wires i ∈ neededWires C := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_finRange g)
  have hp : ∀ a ∈ pre, a ≤ g := by
    have h := List.pairwise_lt_finRange C.size
    rw [hsplit, List.pairwise_append] at h
    exact fun a ha => (h.2.2 a ha g List.mem_cons_self).le
  simp only [neededWires, hsplit, List.foldr_append, List.foldr_cons] at hg ⊢
  have hg' := earlier_foldr_not_add_gate C pre hp hg
  have hg'' := earlier_step_not_add_gate C (show g ≤ g from le_rfl) hg'
  apply mem_needed_foldr
  rw [neededStep, ite_eq_left hg'']
  exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

private theorem scheduleEntry_some {m : ℕ} (C : SE.SchemeCircuit m) {g : Fin C.size}
    {entry : ClosedScheduleEntry C} (h : scheduleEntry C g = some entry) :
    entry.1 = g ∧ .gate g ∈ neededWires C ∧ entry.2.2 = List.ofFn (C.program.lines g).wires ∧
      (match entry.2.1 with
      | .nand => (C.program.lines g).op = .nand
      | .ident => (C.program.lines g).op = .ident) := by
  unfold scheduleEntry at h
  split at h
  · rename_i hw
    generalize he : C.program.lines g = line at h ⊢
    rcases line with ⟨op, wires⟩
    cases op with
    | const b => contradiction
    | nand =>
      cases Option.some.inj h
      exact ⟨rfl, hw, List.ofFn_succ.symm, rfl⟩
    | ident =>
      cases Option.some.inj h
      exact ⟨rfl, hw, List.ofFn_succ.symm, rfl⟩
  · contradiction

private theorem nonconstant_needed_mem_schedule {m : ℕ} (C : SE.SchemeCircuit m) (g : Fin C.size)
    (hg : .gate g ∈ neededWires C) (hc : ∀ b, (C.program.lines g).op ≠ .const b) :
    ∃ entry ∈ SE.closedSchedule C, entry.1 = g := by
  rw [schedule_eq]
  have hsome : (scheduleEntry C g).isSome = true := by
    rw [scheduleEntry, ite_eq_left hg]
    generalize he : C.program.lines g = line at hc ⊢
    rcases line with ⟨op, wires⟩
    cases op with
    | nand => rfl
    | ident => rfl
    | const b => exact (hc b rfl).elim
  obtain ⟨entry, he⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨entry, List.mem_filterMap.mpr ⟨g, List.mem_finRange _, he⟩, (scheduleEntry_some C he).1⟩

/-- The closed Eval schedule keeps program order, so all nonconstant gate operands already
computed belong to the preceding prefix. -/
theorem closedSchedule_ordered {m : ℕ} (C : SE.SchemeCircuit m) :
    (SE.closedSchedule C).Pairwise (fun a b => a.1 < b.1) := by
  rw [schedule_eq]
  apply (List.pairwise_lt_finRange C.size).filterMap
  intro a b hab a' ha' b' hb'
  simpa only [(scheduleEntry_some C ha').1, (scheduleEntry_some C hb').1] using hab

private theorem earlier_entry_mem {m : ℕ} (C : SE.SchemeCircuit m) {pre : List (ClosedScheduleEntry C)}
    {entry earlier : ClosedScheduleEntry C} (hp : pre ++ [entry] <+: SE.closedSchedule C)
    (he : earlier ∈ SE.closedSchedule C) (hlt : earlier.1 < entry.1) : earlier ∈ pre := by
  obtain ⟨suff, hsplit⟩ := hp
  rw [List.append_assoc, List.singleton_append] at hsplit
  rw [← hsplit, List.mem_append, List.mem_cons] at he
  rcases he with he | he | he
  · exact he
  · subst earlier
    exact (lt_irrefl _ hlt).elim
  · have ho := closedSchedule_ordered C
    rw [← hsplit, List.pairwise_append, List.pairwise_cons] at ho
    exact (hlt.asymm (ho.2.1.1 earlier he)).elim

/-- Nonconstant operands of a scheduled gate are scheduled strictly earlier. -/
theorem closedSchedule_operand_mem_prefix {m : ℕ} (C : SE.SchemeCircuit m)
    {pre : List (ClosedScheduleEntry C)} {entry : ClosedScheduleEntry C} (hp : pre ++ [entry] <+: SE.closedSchedule C)
    {g : Fin C.size} (hw : .gate g ∈ entry.2.2) (hc : ∀ b, (C.program.lines g).op ≠ .const b) :
    ∃ earlier ∈ pre, earlier.1 = g := by
  have he : entry ∈ SE.closedSchedule C := hp.sublist.subset (List.mem_append_right _ List.mem_cons_self)
  rw [schedule_eq, List.mem_filterMap] at he
  obtain ⟨a, _, ha⟩ := he
  obtain ⟨ha', hneeded, hops, _⟩ := scheduleEntry_some C ha
  rw [hops] at hw
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hw
  have hg := mem_neededWires_operand C a hneeded i
  rw [hi] at hg
  obtain ⟨earlier, he, he'⟩ := nonconstant_needed_mem_schedule C g hg hc
  refine ⟨earlier, earlier_entry_mem C hp he ?_, he'⟩
  rw [he', ha']
  exact C.program.lt_of_lines_wires_eq_gate a i g hi

/-- If the output wire is a nonconstant gate, its entry appears in the schedule. -/
theorem closedSchedule_output_mem {m : ℕ} (C : SE.SchemeCircuit m)
    {g : Fin C.size} (hout : C.outputs 0 = .gate g) (hc : ∀ b, (C.program.lines g).op ≠ .const b) :
    ∃ entry ∈ SE.closedSchedule C, entry.1 = g := by
  apply nonconstant_needed_mem_schedule C g _ hc
  rw [← hout]
  exact mem_needed_foldr C _ List.mem_cons_self

/-- Evaluating an entry's operand bits gives its original circuit value. -/
theorem closedSchedule_gate_value {m : ℕ} (C : SE.SchemeCircuit m)
    (bits : Fin m → Bool) {entry : ClosedScheduleEntry C} (he : entry ∈ SE.closedSchedule C) :
    let val := C.program.trace SE.schemeInterpretation bits
    let vals := entry.2.2.map val
    entry.2.2.length = (match entry.2.1 with | .nand => 2 | .ident => 1) ∧
      val (.gate entry.1) = (match entry.2.1 with
        | .nand => !(vals.getD 0 false && vals.getD 1 false)
        | .ident => vals.getD 0 false) := by
  rw [schedule_eq, List.mem_filterMap] at he
  obtain ⟨g, _, hg⟩ := he
  have hspec := scheduleEntry_some C hg
  have hv := (C.program.lines_eval SE.schemeInterpretation bits g).symm
  generalize hline : C.program.lines g = line at hv hspec hg
  rcases line with ⟨op, wires⟩
  cases ht : entry.2.1
  · have heq : op = .nand := by simpa only [ht] using hspec.2.2.2
    subst op
    dsimp only
    rw [hspec.1, hspec.2.2.1, List.length_ofFn]
    exact ⟨rfl, hv⟩
  · have heq : op = .ident := by simpa only [ht] using hspec.2.2.2
    subst op
    dsimp only
    rw [hspec.1, hspec.2.2.1, List.length_ofFn]
    exact ⟨rfl, hv⟩

end LevelledHE.Lib.SEClosed

end
