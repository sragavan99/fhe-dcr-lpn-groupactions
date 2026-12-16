module

public import LevelledHE.Defs.Levelled
public import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.IdxOf
import CslibFrontier.Foundations.Data.List.Range

/-! The ordered schedule of Eval. A backward scan retains exactly the gates that reach the output. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib.Circuits

abbrev EvalCircuit := Σ n, Circuit nandSignature n 1
abbrev EvalGateCode := NandOp × List ℕ
abbrev NumberedGate := ℕ × List ℕ
abbrev ScheduledNode := Option (Bool × List ℕ)

/-- Attach each gate's wire number to its ordered operand list. -/
def numberedGates (n : ℕ) (gates : List EvalGateCode) : List NumberedGate :=
  (List.range gates.length).map fun g => (n + g, (gates.getD g (.nand, [])).2)

/-- A gate is kept if it is the output or feeds a gate already kept by the backward scan. -/
def keepGate (out : ℕ) (g : NumberedGate) (kept : List NumberedGate) : List NumberedGate :=
  if g.1 == out || kept.any (fun consumer => consumer.2.contains g.1) then g :: kept else kept

def keptGates (out : ℕ) (gates : List NumberedGate) : List NumberedGate :=
  gates.foldr (keepGate out) []

def consumerDepth (kept : List NumberedGate) (depths : List ℕ) (w : ℕ) : ℕ :=
  ((kept.filter fun g => g.2.contains w).map fun g => depths.getD g.1 0).foldl max 0

/-- Data shared by all rows of the schedule. Lengths and wire depths are computed once. -/
structure EvalScheduleData where
  inputCount : ℕ
  layerCount : ℕ
  outputWire : ℕ
  gates : List EvalGateCode
  kept : List NumberedGate
  depths : List ℕ

def evalScheduleData (L n : ℕ) (code : List EvalGateCode × List ℕ) : EvalScheduleData :=
  let w := code.2.getD 0 0
  ⟨n, L, w, code.1, keptGates w (numberedGates n code.1),
    Circuit.rawDepthTable (σ := nandSignature) n code.1⟩

/-- `none` reserves an inactive wire's position. `true` requests NAND and `false` requests an
identity. The list in either active entry is in operand order, including repeated operands. -/
def scheduledNode (data : EvalScheduleData) (k w : ℕ) : ScheduledNode :=
  let d := data.depths.getD w 0
  if k ≤ data.layerCount ∧
      (w < data.inputCount ∨ data.kept.any (fun g => g.1 == w) = true) ∧
      (k = d ∨ (d < k ∧ k < consumerDepth data.kept data.depths w) ∨
        (w = data.outputWire ∧ d < k)) then
    if data.inputCount ≤ w ∧ d = k then
      some (true, (data.gates.getD (w - data.inputCount) (.nand, [])).2)
    else some (false, [w])
  else none

/-- Layer `k + 1`, in input-then-gate order. -/
def scheduleRow (data : EvalScheduleData) (k : ℕ) : List ScheduledNode :=
  (List.range (data.inputCount + data.gates.length)).map (scheduledNode data (k + 1))

/-- The rows for layers `1` through `L`. -/
def evalSchedule (p : ℕ × EvalCircuit) : List (List ScheduledNode) :=
  let data := evalScheduleData p.1 p.2.1 p.2.2.code
  (List.range p.1).map (scheduleRow data)

section Agreement

variable {n : ℕ} (C : Circuit nandSignature n 1)

private def typedGate (g : Fin C.size) : NumberedGate :=
  (n + g, (C.program.lines g).code.2)

private theorem numberedGates_code :
    numberedGates n C.code.1 = (List.finRange C.size).map (typedGate C) := by
  apply List.ext_getElem
  · simp [numberedGates]
    exact C.length_code_fst
  · intro i hi₁ hi₂
    have hi : i < C.size := by simpa using hi₂
    simp only [numberedGates, List.getElem_map, List.getElem_range, List.getElem_finRange]
    change (n + i, (C.program.code.getD i (.nand, [])).2) = typedGate C ⟨i, hi⟩
    exact congrArg (fun entry : EvalGateCode => (n + i, entry.2))
      (C.program.getD_code ⟨i, hi⟩ (.nand, []))

private theorem typedGate_injective : Function.Injective (typedGate C) := by
  intro a b hab
  have h := congrArg Prod.fst hab
  change n + a.val = n + b.val at h
  exact Fin.ext (by omega)

private theorem typedGate_reads (g : Fin C.size) (w : Wire n C.size) :
    w.toNat ∈ (typedGate C g).2 ↔ GateReads C g w := by
  simp only [typedGate, Line.code, List.mem_ofFn, GateReads]
  exact exists_congr fun _ => ⟨fun h => Wire.toNat_injective h, congrArg Wire.toNat⟩

private theorem gateReads_toNat_lt (g : Fin C.size) {w : Wire n C.size}
    (h : GateReads C g w) : w.toNat < n + g.val := by
  have hcode := C.isCodeFrom_code.getElem g.val (by rw [Circuit.length_code_fst]; exact g.isLt)
  have hget := C.program.getD_code g (.nand, [])
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Program.length_code]; exact g.isLt)] at hget
  have hmem : w.toNat ∈ (C.code.1[g.val]'(by rw [Circuit.length_code_fst]; exact g.isLt)).2 := by
    change w.toNat ∈ (C.program.code[g.val]'(by rw [Program.length_code]; exact g.isLt)).2
    rw [show C.program.code[g.val]'(by rw [Program.length_code]; exact g.isLt) =
        (C.program.lines g).code from hget]
    exact (typedGate_reads C g w).2 h
  simpa only [Nat.add_zero] using hcode.2 _ hmem

private theorem kept_iff (w : Wire n C.size) :
    Kept C w ↔ w = outWire C ∨ ∃ g, Kept C (.gate g) ∧ GateReads C g w := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | tail hab hstep =>
      obtain ⟨g, rfl, hr⟩ := hstep
      exact Or.inr ⟨g, hab, hr⟩
  · rintro (rfl | ⟨g, hg, hr⟩)
    · exact .refl
    · exact hg.tail ⟨g, rfl, hr⟩

private theorem mem_keptGates (scan : List (Fin C.size))
    (hs : scan.Pairwise (· < ·))
    (hu : ∀ g ∈ scan, ∀ j : Fin C.size, g < j → j ∈ scan) :
    ∀ g, typedGate C g ∈ keptGates (outWire C).toNat (scan.map (typedGate C)) ↔
      g ∈ scan ∧ Kept C (.gate g) := by
  induction scan with
  | nil => simp [keptGates]
  | cons a scan ih =>
    rw [List.pairwise_cons] at hs
    have htail : ∀ g ∈ scan, ∀ j : Fin C.size, g < j → j ∈ scan := by
      intro g hg j hgj
      have hj := hu g (List.mem_cons_of_mem _ hg) j hgj
      rcases List.mem_cons.mp hj with rfl | h
      · exact False.elim (lt_asymm hgj (hs.1 _ hg))
      · exact h
    let ks := keptGates (outWire C).toNat (scan.map (typedGate C))
    have hsub : List.Sublist ks (scan.map (typedGate C)) := by
      clear hs hu htail ih
      dsimp [ks]
      induction scan with
      | nil => simp [keptGates]
      | cons a scan ih =>
        simp only [List.map_cons, keptGates, List.foldr_cons, keepGate] at *
        split
        · exact ih.cons_cons _
        · exact ih.cons _
    have istep := ih hs.2 htail
    have ha : typedGate C a ∉ ks := by
      intro hm
      have hm' := (istep a).1 hm
      exact lt_irrefl a (hs.1 a hm'.1)
    have hg : ((typedGate C a).1 == (outWire C).toNat ||
        ks.any (fun consumer => consumer.2.contains (typedGate C a).1)) = true ↔
        Kept C (.gate a) := by
      rw [Bool.or_eq_true, List.any_eq_true, kept_iff]
      apply or_congr
      · simpa only [beq_iff_eq, typedGate, Wire.toNat_gate] using
          (show (Wire.gate (inputCount := n) a).toNat = (outWire C).toNat ↔
              Wire.gate (inputCount := n) a = outWire C from
            ⟨fun h => Wire.toNat_injective h, congrArg Wire.toNat⟩)
      · constructor
        · rintro ⟨p, hp, hr⟩
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp (hsub.subset hp)
          exact ⟨j, ((istep j).1 hp).2, (typedGate_reads C j (.gate a)).1
            (List.contains_iff_mem.mp hr)⟩
        · rintro ⟨j, hj, hr⟩
          have hlt : a < j := by
            have h := gateReads_toNat_lt C j hr
            change n + a.val < n + j.val at h
            change a.val < j.val
            omega
          have hm := hu a (by simp) j hlt
          have hmem : j ∈ scan := by
            rcases List.mem_cons.mp hm with rfl | hm
            · exact False.elim (lt_irrefl _ hlt)
            · exact hm
          exact ⟨typedGate C j, (istep j).2 ⟨hmem, hj⟩,
            List.contains_iff_mem.mpr ((typedGate_reads C j (.gate a)).2 hr)⟩
    intro g
    change typedGate C g ∈ keepGate (outWire C).toNat (typedGate C a) ks ↔
      g ∈ a :: scan ∧ Kept C (.gate g)
    by_cases h : Kept C (.gate a)
    · rw [keepGate, ite_eq_left (hg.2 h), List.mem_cons, List.mem_cons, istep]
      constructor
      · rintro (hm | hm)
        · have ha' := typedGate_injective C hm
          subst g
          exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr hm.1, hm.2⟩
      · rintro ⟨rfl | hm, hk⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hm, hk⟩
    · rw [keepGate, ite_eq_right (fun hz => h (hg.1 hz)), istep, List.mem_cons]
      exact ⟨fun hm => ⟨Or.inr hm.1, hm.2⟩, fun ⟨hm, hk⟩ =>
        ⟨hm.resolve_left (fun he => h (he ▸ hk)), hk⟩⟩


private theorem keptGates_code_eq_mem (g : Fin C.size) :
    typedGate C g ∈ keptGates (outWire C).toNat (numberedGates n C.code.1) ↔ Kept C (.gate g) := by
  rw [numberedGates_code, mem_keptGates]
  · simp [List.mem_finRange]
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_finRange, List.getElem_finRange]
    exact hij
  · intro _ _ j _
    exact List.mem_finRange j

private theorem rawDepthTable_at (w : Wire n C.size) :
    (Circuit.rawDepthTable (σ := nandSignature) n C.code.1).getD w.toNat 0 = layerOf C w := by
  let D : Circuit nandSignature n 1 := ⟨C.program, fun _ => w⟩
  have h := Circuit.rawDepthCode_code_eq_depth D
  simpa [Circuit.rawDepthCode, Circuit.code, D, Circuit.depth, Circuit.outputDepths, Fin.foldl_succ, layerOf] using h

private theorem circuitCode_output : C.code.2.getD 0 0 = (outWire C).toNat := by
  simp [Circuit.code, outWire]

private theorem keptGates_sublist (out : ℕ) (gates : List NumberedGate) :
    (keptGates out gates).Sublist gates := by
  induction gates with
  | nil => simp [keptGates]
  | cons g gs ih =>
    change (keepGate out g (keptGates out gs)).Sublist (g :: gs)
    unfold keepGate
    split
    · exact ih.cons_cons _
    · exact ih.cons _

private theorem consumerDepth_eq (w : Wire n C.size) :
    consumerDepth (keptGates (outWire C).toNat (numberedGates n C.code.1))
      (Circuit.rawDepthTable (σ := nandSignature) n C.code.1) w.toNat = topConsumer C w := by
  let ks := keptGates (outWire C).toNat (numberedGates n C.code.1)
  let ds := Circuit.rawDepthTable (σ := nandSignature) n C.code.1
  change consumerDepth ks ds w.toNat = _
  classical
  have hex : ∀ p ∈ ks, ∃ g : Fin C.size, typedGate C g = p := by
    intro p hp
    have hm := (keptGates_sublist _ _).subset hp
    rw [numberedGates_code] at hm
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨g, rfl⟩
  unfold consumerDepth topConsumer
  apply Nat.le_antisymm
  · apply List.foldl_max_le (Nat.zero_le _)
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    rw [List.mem_filter] at hp
    obtain ⟨g, rfl⟩ := hex _ hp.1
    rw [show ds.getD (typedGate C g).1 0 = layerOf C (.gate g) from
      rawDepthTable_at C (.gate g)]
    have hg : g ∈ Finset.univ.filter (fun g => Kept C (.gate g) ∧ GateReads C g w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (keptGates_code_eq_mem C g).1 hp.1,
        (typedGate_reads C g w).1 (List.contains_iff_mem.mp hp.2)⟩
    exact Finset.le_sup (f := fun g => layerOf C (.gate g)) hg
  · apply Finset.sup_le
    intro g hg
    obtain ⟨hk, hr⟩ := (Finset.mem_filter.mp hg).2
    apply List.mem_le_foldl_max
    refine List.mem_map.mpr ⟨typedGate C g, List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (keptGates_code_eq_mem C g).2 hk
    · exact List.contains_iff_mem.mpr ((typedGate_reads C g w).2 hr)
    · exact rawDepthTable_at C (.gate g)

private theorem keptGates_any_gate (g : Fin C.size) :
    (keptGates (outWire C).toNat (numberedGates n C.code.1)).any
      (fun consumer => consumer.1 == (Wire.gate (inputCount := n) g).toNat) = true ↔
        Kept C (.gate g) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, he⟩
    have hm := (keptGates_sublist _ _).subset hp
    rw [numberedGates_code] at hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    have hn : n + j.val = n + g.val := beq_iff_eq.mp he
    have hj : j = g := Fin.ext (by omega)
    exact (keptGates_code_eq_mem C g).1 (hj ▸ hp)
  · exact fun h => ⟨typedGate C g, (keptGates_code_eq_mem C g).2 h, beq_self_eq_true _⟩

private theorem typedGate_operands (g : Fin C.size) :
    (typedGate C g).2 = [(C.program.lines g).wires 0, (C.program.lines g).wires 1].map Wire.toNat := by
  simp [typedGate, Line.code, List.ofFn_succ]

open Classical in
/-- A schedule entry has the exact semantics of the frozen node predicate and operand order. -/
theorem scheduledNode_eq (L k : ℕ) (w : Wire n C.size) :
    scheduledNode (evalScheduleData L n C.code) k w.toNat =
      if IsNode C L w k then
        some ((match nodeType C w k with | .nand => true | .ident => false),
          (operandWires C w k).map Wire.toNat)
      else none := by
  classical
  have hactive :
      (w.toNat < n ∨ (keptGates (outWire C).toNat (numberedGates n C.code.1)).any
        (fun g => g.1 == w.toNat) = true) ↔ (∃ i, w = Wire.input i) ∨ Kept C w := by
    cases w with
    | input i => simp [Wire.toNat_input, i.isLt]
    | gate g =>
      have h : ¬ (Wire.gate (inputCount := n) g).toNat < n := by simp
      simpa only [h, false_or, Wire.gate.injEq, reduceCtorEq, exists_false] using
        keptGates_any_gate C g
  have hout : w.toNat = (outWire C).toNat ↔ w = outWire C :=
    ⟨fun h => Wire.toNat_injective h, congrArg Wire.toNat⟩
  by_cases hnode : IsNode C L w k
  · rw [ite_eq_left hnode]
    simp only [scheduledNode, evalScheduleData, circuitCode_output, rawDepthTable_at,
      consumerDepth_eq, hactive, hout]
    split
    · cases w with
      | input i => simp [i.isLt.not_ge, nodeType, operandWires]
      | gate g =>
        simp only [Wire.toNat_gate, Nat.le_add_right, true_and, Nat.add_sub_cancel_left,
          nodeType, operandWires]
        by_cases h : layerOf C (.gate g) = k
        · simp only [h, ite_true]
          have hg := C.program.getD_code g (.nand, [])
          change C.code.1.getD g (.nand, []) = _ at hg
          rw [hg]
          exact congrArg (fun wires => some (true, wires)) (typedGate_operands C g)
        · simp [h]
    · rename_i hn
      exact False.elim (hn hnode)
  · rw [ite_eq_right hnode]
    simp only [scheduledNode, evalScheduleData, circuitCode_output, rawDepthTable_at,
      consumerDepth_eq, hactive, hout]
    split
    · rename_i hn
      exact False.elim (hnode hn)
    · rfl

/-- The physical wire order is exactly the contiguous order used by the serialized circuit. -/
theorem wireList_map_toNat : (wireList C).map Wire.toNat = List.range (n + C.size) := by
  apply List.ext_getElem
  · simp [wireList]
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_range]
    change (((List.finRange n).map Wire.input ++ (List.finRange C.size).map Wire.gate)[i]'(by simpa using h₂) : Wire n C.size).toNat = i
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hi)]
      simp [Nat.add_sub_of_le (Nat.le_of_not_gt hi)]

/-- The original Eval lookup agrees with the numeric wire code. -/
theorem wireList_idxOf (w : Wire n C.size) : (wireList C).idxOf w = w.toNat := by
  rw [← List.idxOf_map_of_injective (f := Wire.toNat) Wire.toNat_injective,
    wireList_map_toNat, List.idxOf_range_of_lt w.toNat_lt]

end Agreement

end LevelledHE.Lib.EfficiencyAlt

end
