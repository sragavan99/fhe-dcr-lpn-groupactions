module

public import LevelledHE.Defs.G.ClosedCorrectness
public import LevelledHE.Lib.GLevelled.Circuit

@[expose] public section

namespace LevelledHE.Lib.GClosed

open Cslib.Circuits G
open P2 (BooleanCircuit LevelledVoteGate levelledVoteSignature levelledVoteInterpretation)

private def coneStep (C : BooleanCircuit) (cone : Finset (Wire C.1 C.2.size))
    (g : Fin C.2.size) : Finset (Wire C.1 C.2.size) :=
  if Wire.gate g ∈ cone then
    insert ((C.2.program.lines g).wires 0) (insert ((C.2.program.lines g).wires 1) cone)
  else cone

private theorem coneStep_mono (C : BooleanCircuit)
    (cone : Finset (Wire C.1 C.2.size)) (g : Fin C.2.size) : cone ⊆ coneStep C cone g := by
  intro w hw
  by_cases hg : Wire.gate g ∈ cone <;> simp [coneStep, hg, hw]

private theorem coneFold_mono (C : BooleanCircuit) (gs : List (Fin C.2.size))
    (cone : Finset (Wire C.1 C.2.size)) : cone ⊆ gs.foldl (coneStep C) cone := by
  induction gs generalizing cone with
  | nil => exact fun _ hx => hx
  | cons g gs ih => exact (coneStep_mono C cone g).trans (ih _)

theorem closedOutputCone_output (C : BooleanCircuit) :
    C.2.outputs 0 ∈ P2.closedOutputCone C :=
  coneFold_mono C _ _ (Finset.mem_singleton_self _)

theorem closed_original_operand_lt (C : BooleanCircuit) (g : Fin C.2.size) (i : Fin 2) :
    ((C.2.program.lines g).wires i).toNat < C.1 + g.val := by
  cases h : (C.2.program.lines g).wires i with
  | input j => exact j.isLt.trans_le (Nat.le_add_right _ _)
  | gate j =>
    exact Nat.add_lt_add_left (C.2.program.lt_of_lines_wires_eq_gate g i j h) _

private theorem bigger_gate_mem_fold_iff (C : BooleanCircuit) (gs : List (Fin C.2.size))
    (cone : Finset (Wire C.1 C.2.size)) (g : Fin C.2.size)
    (hlt : ∀ k ∈ gs, k.val ≤ g.val) :
    Wire.gate g ∈ gs.foldl (coneStep C) cone ↔ Wire.gate g ∈ cone := by
  induction gs generalizing cone with
  | nil => rfl
  | cons k gs ih =>
    rw [List.foldl_cons, ih _ (fun m hm => hlt m (List.mem_cons_of_mem _ hm))]
    have hn (i : Fin 2) : (Wire.gate g : Wire C.1 C.2.size) ≠ (C.2.program.lines k).wires i := by
      intro heq
      have h := closed_original_operand_lt C k i
      rw [← heq, Wire.toNat_gate] at h
      exact (Nat.not_lt_of_ge (Nat.add_le_add_left (hlt k (List.mem_cons_self ..)) _)) h
    by_cases hk : Wire.gate k ∈ cone <;> simp [coneStep, hk, hn]

theorem closedOutputCone_operand (C : BooleanCircuit) {g : Fin C.2.size}
    (hg : Wire.gate g ∈ P2.closedOutputCone C) (i : Fin 2) :
    (C.2.program.lines g).wires i ∈ P2.closedOutputCone C := by
  let gs := (List.finRange C.2.size).reverse
  obtain ⟨before, after, hsplit⟩ := List.append_of_mem (show g ∈ gs by simp [gs])
  have sorted : gs.Pairwise (fun a b : Fin C.2.size => b.val < a.val) := by
    rw [List.pairwise_reverse, List.pairwise_iff_getElem]
    simp only [List.getElem_finRange, Fin.val_cast]
    exact fun _ _ _ _ h => h
  rw [hsplit] at sorted
  have hlt : ∀ k ∈ after, k.val ≤ g.val := fun k hk =>
    ((List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 k hk).le
  let prior := before.foldl (coneStep C) {C.2.outputs 0}
  change Wire.gate g ∈ gs.foldl (coneStep C) {C.2.outputs 0} at hg
  change _ ∈ gs.foldl (coneStep C) {C.2.outputs 0}
  rw [hsplit, List.foldl_append, List.foldl_cons] at hg ⊢
  change Wire.gate g ∈ after.foldl (coneStep C) (coneStep C prior g) at hg
  have hhere : Wire.gate g ∈ prior := by
    have h := (bigger_gate_mem_fold_iff C after _ g hlt).mp hg
    apply (bigger_gate_mem_fold_iff C [g] prior g (by simp)).mp
    exact h
  apply coneFold_mono
  change _ ∈ coneStep C prior g
  rw [coneStep, ite_eq_left hhere]
  fin_cases i <;> simp

/-- Original wires in the closed cone have a directed path to the original output. -/
def ClosedWireOperand (C : BooleanCircuit) (lhs rhs : Wire C.1 C.2.size) : Prop :=
  ∃ g : Fin C.2.size, rhs = .gate g ∧ ∃ i : Fin 2, lhs = (C.2.program.lines g).wires i

theorem closedOutputCone_path (C : BooleanCircuit) {w : Wire C.1 C.2.size}
    (hw : w ∈ P2.closedOutputCone C) :
    Relation.ReflTransGen (ClosedWireOperand C) w (C.2.outputs 0) := by
  have fold_path (gs : List (Fin C.2.size)) (cone : Finset (Wire C.1 C.2.size))
      (h : ∀ x ∈ cone, Relation.ReflTransGen (ClosedWireOperand C) x (C.2.outputs 0)) :
      ∀ x ∈ gs.foldl (coneStep C) cone,
        Relation.ReflTransGen (ClosedWireOperand C) x (C.2.outputs 0) := by
    induction gs generalizing cone with
    | nil => exact h
    | cons g gs ih =>
      apply ih
      intro x hx
      by_cases hg : Wire.gate g ∈ cone
      · rw [coneStep, ite_eq_left hg, Finset.mem_insert, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact (h _ hg).head ⟨g, rfl, 0, rfl⟩
        · exact (h _ hg).head ⟨g, rfl, 1, rfl⟩
        · exact h _ hx
      · rw [coneStep, ite_eq_right hg] at hx
        exact h _ hx
  exact fold_path _ {C.2.outputs 0} (by simp [Relation.ReflTransGen.refl]) w hw

private def initialGates (C : BooleanCircuit) (fresh : Fin C.1 → Bool) : List ClosedGate :=
  (List.finRange C.1).filterMap fun i =>
    if Wire.input i ∈ P2.closedOutputCone C ∧ fresh i = true then some (.initial i.val) else none

private def nandGates (C : BooleanCircuit) : List ClosedGate :=
  (List.finRange C.2.size).filterMap fun i =>
    if Wire.gate i ∈ P2.closedOutputCone C then
      let line := C.2.program.lines i
      some (.nand (C.1 + i.val) (line.wires 0).toNat (line.wires 1).toNat)
    else none

theorem closedGates_length_pos (C : BooleanCircuit) (fresh : Fin C.1 → Bool) :
    0 < (closedGates C fresh).length := by
  change 0 < (initialGates C fresh ++ nandGates C ++ [ClosedGate.identity C.size (C.2.outputs 0).toNat]).length
  simp only [List.length_append, List.length_singleton, Nat.zero_lt_succ]

theorem closedGates_length_le (C : BooleanCircuit) (fresh : Fin C.1 → Bool) :
    (closedGates C fresh).length ≤ C.size + 1 := by
  have hi : (initialGates C fresh).length ≤ C.1 := by
    unfold initialGates
    exact (List.length_filterMap_le _ _).trans List.length_finRange.le
  have hn : (nandGates C).length ≤ C.2.size := by
    unfold nandGates
    exact (List.length_filterMap_le _ _).trans List.length_finRange.le
  change (initialGates C fresh ++ nandGates C ++ [ClosedGate.identity C.size (C.2.outputs 0).toNat]).length ≤ _
  simp only [List.length_append, List.length_singleton]
  change _ ≤ C.1 + C.2.size + 1
  omega

theorem mem_closedGates {C : BooleanCircuit} {fresh : Fin C.1 → Bool} {gate : ClosedGate} :
    gate ∈ closedGates C fresh ↔
      (∃ i : Fin C.1, Wire.input i ∈ P2.closedOutputCone C ∧ fresh i = true ∧
        gate = .initial i.val) ∨
      (∃ g : Fin C.2.size, Wire.gate g ∈ P2.closedOutputCone C ∧
        gate = .nand (C.1 + g.val) ((C.2.program.lines g).wires 0).toNat
          ((C.2.program.lines g).wires 1).toNat) ∨
      gate = .identity C.size (C.2.outputs 0).toNat := by
  change gate ∈ initialGates C fresh ++ nandGates C ++ _ ↔ _
  simp only [List.mem_append, List.mem_singleton, initialGates, nandGates, List.mem_filterMap,
    List.mem_finRange, true_and]
  rw [or_assoc]
  refine or_congr ?_ (or_congr ?_ Iff.rfl)
  · apply exists_congr
    intro i
    by_cases h : Wire.input i ∈ P2.closedOutputCone C ∧ fresh i = true
    · simp [h, eq_comm]
    · simp only [h, ite_false, reduceCtorEq, false_iff, not_and]
      exact fun hc ht _ => h ⟨hc, ht⟩
  · apply exists_congr
    intro i
    by_cases h : Wire.gate i ∈ P2.closedOutputCone C <;> simp [h, eq_comm]

private theorem finRange_ascending (n : ℕ) :
    (List.finRange n).Pairwise (fun i j : Fin n => i.val < j.val) := by
  rw [List.pairwise_iff_getElem]
  simp only [List.getElem_finRange, Fin.val_cast]
  exact fun _ _ _ _ h => h

theorem closedGates_sorted (C : BooleanCircuit) (fresh : Fin C.1 → Bool) :
    (closedGates C fresh).Pairwise (fun a b => a.wire < b.wire) := by
  have hi : (initialGates C fresh).Pairwise (fun a b => a.wire < b.wire) := by
    rw [initialGates, List.pairwise_filterMap]
    apply (finRange_ascending C.1).imp
    intro i j h a ha b hb
    split at ha <;> split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at ha hb
    cases ha
    cases hb
    exact h
  have hn : (nandGates C).Pairwise (fun a b => a.wire < b.wire) := by
    rw [nandGates, List.pairwise_filterMap]
    apply (finRange_ascending C.2.size).imp
    intro i j h a ha b hb
    split at ha <;> split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at ha hb
    cases ha
    cases hb
    exact Nat.add_lt_add_left h _
  have hib (gate : ClosedGate) (hg : gate ∈ initialGates C fresh) : gate.wire < C.1 := by
    obtain ⟨i, _, heq⟩ := List.mem_filterMap.mp hg
    split at heq <;> simp only [Option.some.injEq, reduceCtorEq] at heq
    cases heq
    exact i.isLt
  have hnb (gate : ClosedGate) (hg : gate ∈ nandGates C) : C.1 ≤ gate.wire ∧ gate.wire < C.size := by
    obtain ⟨i, _, heq⟩ := List.mem_filterMap.mp hg
    split at heq <;> simp only [Option.some.injEq, reduceCtorEq] at heq
    cases heq
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  change (initialGates C fresh ++ nandGates C ++ _).Pairwise _
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hi, hn, ?_⟩, by simp, ?_⟩
  · intro a ha b hb
    exact (hib a ha).trans_le (hnb b hb).1
  · intro a ha b hb
    rw [List.mem_singleton] at hb
    subst b
    rcases List.mem_append.mp ha with ha | ha
    · exact (hib a ha).trans_le (Nat.le_add_right _ _)
    · exact (hnb a ha).2

def closedGateIndex (gates : List ClosedGate) (wire : ℕ) : ℕ :=
  gates.findIdx fun gate => gate.wire == wire

theorem closedGateIndex_lt {gates : List ClosedGate} {gate : ClosedGate} (h : gate ∈ gates) :
    closedGateIndex gates gate.wire < gates.length :=
  List.findIdx_lt_length_of_exists ⟨gate, h, beq_self_eq_true _⟩

theorem closedGateIndex_wire {gates : List ClosedGate} {wire : ℕ}
    (h : closedGateIndex gates wire < gates.length) :
    (gates.get ⟨closedGateIndex gates wire, h⟩).wire = wire :=
  beq_iff_eq.mp (List.findIdx_getElem (w := h))

theorem closedGateIndex_eq {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    (u : Fin (closedGates C fresh).length) :
    closedGateIndex (closedGates C fresh) ((closedGates C fresh).get u).wire = u.val := by
  apply (List.findIdx_eq u.isLt).mpr
  refine ⟨beq_self_eq_true _, ?_⟩
  intro j hj
  have hw := (List.pairwise_iff_getElem.mp (closedGates_sorted C fresh)) j u.val
    (hj.trans u.isLt) u.isLt hj
  exact beq_eq_false_iff_ne.mpr hw.ne

theorem closedGateIndex_lt_of_wire_lt {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    (u : Fin (closedGates C fresh).length) (w : ℕ)
    (hw : closedGateIndex (closedGates C fresh) w < (closedGates C fresh).length)
    (h : w < ((closedGates C fresh).get u).wire) :
    closedGateIndex (closedGates C fresh) w < u.val := by
  let v : Fin (closedGates C fresh).length := ⟨closedGateIndex (closedGates C fresh) w, hw⟩
  have hv : ((closedGates C fresh).get v).wire = w := closedGateIndex_wire hw
  rcases trichotomous_of LT.lt v.val u.val with hl | heq | hg
  · exact hl
  · have hEq : v = u := Fin.ext heq
    rw [hEq] at hv
    exact False.elim (h.ne hv.symm)
  · have hn := (List.pairwise_iff_getElem.mp (closedGates_sorted C fresh)) u.val v.val
      u.isLt v.isLt hg
    change ((closedGates C fresh).get u).wire < ((closedGates C fresh).get v).wire at hn
    rw [hv] at hn
    exact False.elim (Nat.lt_asymm h hn)

def closedOperandCode (gates : List ClosedGate) (inputs wire : ℕ) : ℕ :=
  let index := closedGateIndex gates wire
  if index < gates.length then inputs + index else wire

theorem closedOperandCode_lt {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    (u : Fin (closedGates C fresh).length) (w : Wire C.1 C.2.size)
    (hlive : w ∈ P2.closedOutputCone C)
    (hlt : w.toNat < ((closedGates C fresh).get u).wire) :
    closedOperandCode (closedGates C fresh) C.1 w.toNat < C.1 + u.val := by
  unfold closedOperandCode
  dsimp only
  split
  · exact Nat.add_lt_add_left (closedGateIndex_lt_of_wire_lt u _ ‹_› hlt) _
  · cases w with
    | input i => exact i.isLt.trans_le (Nat.le_add_right _ _)
    | gate g =>
      have hm : ClosedGate.nand (C.1 + g.val) ((C.2.program.lines g).wires 0).toNat
          ((C.2.program.lines g).wires 1).toNat ∈ closedGates C fresh :=
        mem_closedGates.mpr (Or.inr (Or.inl ⟨g, hlive, rfl⟩))
      exact False.elim (‹¬ _› (closedGateIndex_lt hm))

def closedGateCode (gates : List ClosedGate) (inputs : ℕ) :
    ClosedGate → LevelledVoteGate × List ℕ
  | .initial w => (.identity, [w])
  | .nand _ l r => (.nand, [closedOperandCode gates inputs l, closedOperandCode gates inputs r])
  | .identity _ w => (.identity, [closedOperandCode gates inputs w])

theorem closedGateCode_valid {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    (u : Fin (closedGates C fresh).length) :
    let gates := closedGates C fresh
    let code := closedGateCode gates C.1 (gates.get u)
    code.2.length = levelledVoteSignature.Arity code.1 ∧ ∀ w ∈ code.2, w < C.1 + u.val := by
  let gates := closedGates C fresh
  show (closedGateCode gates C.1 (gates.get u)).2.length = _ ∧ _
  have hm := mem_closedGates.mp (List.get_mem gates u)
  rcases hm with ⟨i, _, _, hi⟩ | ⟨g, hg, hi⟩ | hi
  · rw [hi]
    refine ⟨rfl, fun w hw => ?_⟩
    change w ∈ [i.val] at hw
    rw [List.mem_singleton.mp hw]
    exact i.isLt.trans_le (Nat.le_add_right _ _)
  · have hb (j : Fin 2) : ((C.2.program.lines g).wires j).toNat < (gates.get u).wire := by
      rw [hi]
      exact closed_original_operand_lt C g j
    have h0 := closedOperandCode_lt u _ (closedOutputCone_operand C hg 0) (hb 0)
    have h1 := closedOperandCode_lt u _ (closedOutputCone_operand C hg 1) (hb 1)
    rw [hi]
    refine ⟨rfl, fun w hw => ?_⟩
    change w ∈ [_, _] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h
    · rw [h]
      exact h0
    · rw [h]
      exact h1
  · have hb : (C.2.outputs 0).toNat < (gates.get u).wire := by
      rw [hi]
      exact (C.2.outputs 0).toNat_lt
    have h0 := closedOperandCode_lt u _ (closedOutputCone_output C) hb
    rw [hi]
    refine ⟨rfl, fun w hw => ?_⟩
    change w ∈ [_] at hw
    rw [List.mem_singleton.mp hw]
    exact h0

private theorem cast_program_code {σ : Signature} {n g h : ℕ} (e : g = h)
    (p : Program σ n g) : (e ▸ p : Program σ n h).code = p.code := by
  cases e
  rfl

private theorem cast_wire_toNat {n g h : ℕ} (e : g = h)
    (w : Wire n g) : (e ▸ w : Wire n h).toNat = w.toNat := by
  cases e
  rfl

theorem closedVoteCircuit_exists (C : BooleanCircuit) (fresh : Fin C.1 → Bool) :
    ∃ (V : Circuit levelledVoteSignature C.1 1) (h : V.size = (closedGates C fresh).length),
      closedVoteCircuit C fresh = some V ∧
      let gates := closedGates C fresh
      let plan : Program levelledVoteSignature C.1 gates.length := h ▸ V.program
      let output : Wire C.1 gates.length := h ▸ V.outputs 0
      (∀ u : Fin gates.length, (plan.lines u).code = closedGateCode gates C.1 (gates.get u)) ∧
      ∃ out : Fin gates.length, output = .gate out ∧ out.val + 1 = gates.length := by
  let gates := closedGates C fresh
  let code := gates.map (closedGateCode gates C.1)
  let last := gates.length - 1
  have hlength : last + 1 = gates.length := by
    have h := closedGates_length_pos C fresh
    change 0 < gates.length at h
    dsimp [last]
    omega
  have hlast : last < gates.length := by omega
  let serialized : List (levelledVoteSignature.Op × List ℕ) × List ℕ :=
    (code, [C.1 + last])
  have hcode : (Circuit.ofCode (σ := levelledVoteSignature) C.1 1 serialized).isSome := by
    apply Circuit.isSome_ofCode_iff.mpr
    refine ⟨?_, rfl, ?_⟩
    · apply Program.isCodeFrom_of_getElem
      intro j hj
      have hb : j < gates.length := by simpa only [serialized, code, List.length_map] using hj
      simpa only [serialized, code, gates, List.getElem_map, List.get_eq_getElem, Nat.add_zero] using
        closedGateCode_valid (C := C) (fresh := fresh) ⟨j, hb⟩
    · intro i hi
      change i ∈ [C.1 + last] at hi
      rw [List.mem_singleton.mp hi]
      exact Nat.add_lt_add_left (by simpa only [serialized, code, List.length_map] using hlast) _
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp hcode
  have hfull := Circuit.code_of_ofCode_eq_some hV
  have hfirst : V.program.code = code := congrArg Prod.fst hfull
  have h : V.size = gates.length := by
    rw [← Program.length_code V.program, hfirst, List.length_map]
  have hvote : closedVoteCircuit C fresh = some V := by
    have he : closedVoteCircuit C fresh = Circuit.ofCode C.1 1 serialized := by
      unfold closedVoteCircuit
      have hr : C.1 + gates.length - 1 = C.1 + last := by omega
      change Circuit.ofCode (σ := levelledVoteSignature) C.1 1 (code, [C.1 + gates.length - 1]) = _
      rw [hr]
    rw [he]
    exact hV
  refine ⟨V, h, hvote, ?_, ⟨last, hlast⟩, ?_, hlength⟩
  · dsimp only
    let plan : Program levelledVoteSignature C.1 gates.length := h ▸ V.program
    intro u
    have hc : plan.code = code := (cast_program_code h V.program).trans hfirst
    have hu : u.val < plan.code.length := by rw [Program.length_code]; exact u.isLt
    have hu' : u.val < code.length := hc ▸ hu
    have he := plan.getD_code u ((plan.lines u).code)
    rw [hc, List.getD_eq_getElem _ _ hu', List.getElem_map] at he
    exact he.symm
  · apply Wire.toNat_injective
    rw [cast_wire_toNat, Wire.toNat_gate]
    have hsecond : List.ofFn (fun i => (V.outputs i).toNat) = [C.1 + last] :=
      congrArg Prod.snd hfull
    simpa only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] using hsecond

private theorem get_closedGateIndex {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    {gate : ClosedGate} (hm : gate ∈ closedGates C fresh) :
    (closedGates C fresh).get ⟨closedGateIndex (closedGates C fresh) gate.wire,
      closedGateIndex_lt hm⟩ = gate := by
  obtain ⟨u, hu⟩ := List.get_of_mem hm
  have hi : closedGateIndex (closedGates C fresh) gate.wire = u.val := by
    rw [← hu]
    exact closedGateIndex_eq u
  convert hu using 2
  exact Fin.ext hi

theorem initial_closedGate_mem {C : BooleanCircuit} {fresh : Fin C.1 → Bool} {i : Fin C.1}
    (hi : Wire.input i ∈ P2.closedOutputCone C) (hf : fresh i = true) :
    ClosedGate.initial i.val ∈ closedGates C fresh :=
  mem_closedGates.mpr (Or.inl ⟨i, hi, hf, rfl⟩)

theorem nand_closedGate_mem {C : BooleanCircuit} (fresh : Fin C.1 → Bool) {g : Fin C.2.size}
    (hg : Wire.gate g ∈ P2.closedOutputCone C) :
    ClosedGate.nand (C.1 + g.val) ((C.2.program.lines g).wires 0).toNat
      ((C.2.program.lines g).wires 1).toNat ∈ closedGates C fresh :=
  mem_closedGates.mpr (Or.inr (Or.inl ⟨g, hg, rfl⟩))

theorem closedGateIndex_input_absent {C : BooleanCircuit} {fresh : Fin C.1 → Bool} {i : Fin C.1}
    (hf : fresh i = false) :
    closedGateIndex (closedGates C fresh) i.val = (closedGates C fresh).length := by
  apply List.findIdx_eq_length_of_false
  intro g hg
  apply beq_eq_false_iff_ne.mpr
  rcases mem_closedGates.mp hg with ⟨j, _, h, rfl⟩ | ⟨j, _, rfl⟩ | rfl
  · intro he
    have he' : j = i := Fin.ext he
    rw [he', hf] at h
    exact Bool.noConfusion h
  · change C.1 + j.val ≠ i.val
    have hi := i.isLt
    omega
  · change C.1 + C.2.size ≠ i.val
    have hi := i.isLt
    omega

/-- A live original wire resolves to its lane-producing gate, or to an evaluated input. -/
def closedLiveWire {C : BooleanCircuit} (fresh : Fin C.1 → Bool) (w : Wire C.1 C.2.size)
    (hw : w ∈ P2.closedOutputCone C) : Wire C.1 (closedGates C fresh).length :=
  match w with
  | .input i =>
    if h : fresh i = true then
      .gate ⟨closedGateIndex (closedGates C fresh) i.val,
        closedGateIndex_lt (initial_closedGate_mem hw h)⟩
    else .input i
  | .gate g =>
    .gate ⟨closedGateIndex (closedGates C fresh) (C.1 + g.val),
      closedGateIndex_lt (nand_closedGate_mem fresh hw)⟩

theorem closedLiveWire_code {C : BooleanCircuit} (fresh : Fin C.1 → Bool) (w : Wire C.1 C.2.size)
    (hw : w ∈ P2.closedOutputCone C) :
    (closedLiveWire fresh w hw).toNat = closedOperandCode (closedGates C fresh) C.1 w.toNat := by
  cases w with
  | input i =>
    by_cases hf : fresh i = true
    · simp only [closedLiveWire, dite_eq_left hf, Wire.toNat_gate, Wire.toNat_input, closedOperandCode]
      have hb : closedGateIndex (closedGates C fresh) i.val < (closedGates C fresh).length :=
        closedGateIndex_lt (initial_closedGate_mem hw hf)
      exact (ite_eq_left hb).symm
    · have hf' := Bool.eq_false_of_not_eq_true hf
      simp only [closedLiveWire, dite_eq_right hf, Wire.toNat_input, closedOperandCode,
        closedGateIndex_input_absent hf', lt_self_iff_false, ite_false]
  | gate g =>
    simp only [closedLiveWire, Wire.toNat_gate, closedOperandCode]
    have hb : closedGateIndex (closedGates C fresh) (C.1 + g.val) < (closedGates C fresh).length :=
      closedGateIndex_lt (nand_closedGate_mem fresh hw)
    exact (ite_eq_left hb).symm

theorem closedLiveWire_input_true {C : BooleanCircuit} {fresh : Fin C.1 → Bool} {i : Fin C.1}
    (hi : Wire.input i ∈ P2.closedOutputCone C) (hf : fresh i = true) :
    ∃ u : Fin (closedGates C fresh).length,
      closedLiveWire fresh (.input i) hi = .gate u ∧ (closedGates C fresh).get u = .initial i.val := by
  refine ⟨⟨closedGateIndex (closedGates C fresh) i.val,
    closedGateIndex_lt (initial_closedGate_mem hi hf)⟩, ?_, ?_⟩
  · simp only [closedLiveWire, dite_eq_left hf]
  · exact get_closedGateIndex (initial_closedGate_mem hi hf)

theorem closedLiveWire_input_false {C : BooleanCircuit} {fresh : Fin C.1 → Bool} {i : Fin C.1}
    (hi : Wire.input i ∈ P2.closedOutputCone C) (hf : fresh i = false) :
    closedLiveWire fresh (.input i) hi = .input i := by
  simp only [closedLiveWire, hf, Bool.false_eq_true, dite_false]

theorem closedLiveWire_gate {C : BooleanCircuit} (fresh : Fin C.1 → Bool) {i : Fin C.2.size}
    (hi : Wire.gate i ∈ P2.closedOutputCone C) :
    ∃ u : Fin (closedGates C fresh).length,
      closedLiveWire fresh (.gate i) hi = .gate u ∧
      (closedGates C fresh).get u = .nand (C.1 + i.val) ((C.2.program.lines i).wires 0).toNat
        ((C.2.program.lines i).wires 1).toNat := by
  exact ⟨_, rfl, get_closedGateIndex (nand_closedGate_mem fresh hi)⟩

theorem closedLiveWire_matches_stage {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    {u : Fin (closedGates C fresh).length} {w : Wire C.1 C.2.size}
    (hw : w ∈ P2.closedOutputCone C) (h : ((closedGates C fresh).get u).wire = w.toNat) :
    closedLiveWire fresh w hw = .gate u := by
  have he := closedGateIndex_eq u
  rw [h] at he
  have hb : closedGateIndex (closedGates C fresh) w.toNat < (closedGates C fresh).length :=
    he.symm ▸ u.isLt
  apply Wire.toNat_injective
  rw [closedLiveWire_code, closedOperandCode, ite_eq_left hb, he, Wire.toNat_gate]

private theorem closed_line_eq_of_code_eq {n k : ℕ}
    {line other : Line levelledVoteSignature n k} (h : line.code = other.code) :
    line = other :=
  Option.some.inj (by rw [← Line.ofCode_code line, h, Line.ofCode_code])

def closedUnaryLine {n k : ℕ} (w : Wire n k) : Line levelledVoteSignature n k :=
  ⟨.identity, fun _ => w⟩

def closedBinaryLine {n k : ℕ} (w₀ w₁ : Wire n k) : Line levelledVoteSignature n k :=
  ⟨.nand, Fin.cases w₀ (fun _ => w₁)⟩

theorem closedUnaryLine_code {n k : ℕ} (w : Wire n k) :
    (closedUnaryLine w).code = (.identity, [w.toNat]) := by
  simp only [closedUnaryLine, Line.code, List.ofFn_succ, List.ofFn_zero]

theorem closedBinaryLine_code {n k : ℕ} (w₀ w₁ : Wire n k) :
    (closedBinaryLine w₀ w₁).code = (.nand, [w₀.toNat, w₁.toNat]) := by
  simp only [closedBinaryLine, Line.code, List.ofFn_succ, List.ofFn_zero,
    Fin.cases_zero, Fin.cases_succ]

theorem closedVoteLine_initial {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    {plan : Program levelledVoteSignature C.1 (closedGates C fresh).length}
    {u : Fin (closedGates C fresh).length} {i : Fin C.1}
    (hc : (plan.lines u).code = closedGateCode (closedGates C fresh) C.1 ((closedGates C fresh).get u))
    (hu : (closedGates C fresh).get u = .initial i.val) :
    plan.lines u = closedUnaryLine (.input i) := by
  apply closed_line_eq_of_code_eq
  rw [hc, hu, closedUnaryLine_code]
  rfl

theorem closedVoteLine_nand {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    {plan : Program levelledVoteSignature C.1 (closedGates C fresh).length}
    {u : Fin (closedGates C fresh).length} {g : Fin C.2.size}
    (hc : (plan.lines u).code = closedGateCode (closedGates C fresh) C.1 ((closedGates C fresh).get u))
    (hg : Wire.gate g ∈ P2.closedOutputCone C)
    (hu : (closedGates C fresh).get u = .nand (C.1 + g.val) ((C.2.program.lines g).wires 0).toNat
      ((C.2.program.lines g).wires 1).toNat) :
    plan.lines u = closedBinaryLine
      (closedLiveWire fresh ((C.2.program.lines g).wires 0) (closedOutputCone_operand C hg 0))
      (closedLiveWire fresh ((C.2.program.lines g).wires 1) (closedOutputCone_operand C hg 1)) := by
  apply closed_line_eq_of_code_eq
  rw [hc, hu, closedBinaryLine_code, closedLiveWire_code, closedLiveWire_code]
  rfl

theorem closedGate_last {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    {u : Fin (closedGates C fresh).length} (hu : u.val + 1 = (closedGates C fresh).length) :
    (closedGates C fresh).get u = .identity C.size (C.2.outputs 0).toNat := by
  let gs := initialGates C fresh ++ nandGates C
  have he : u.val = gs.length := by
    change u.val + 1 = (gs ++ [ClosedGate.identity C.size (C.2.outputs 0).toNat]).length at hu
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hu
    exact hu
  have hf : (gs ++ [ClosedGate.identity C.size (C.2.outputs 0).toNat])[u.val]? =
      some (ClosedGate.identity C.size (C.2.outputs 0).toNat) := by
    rw [List.getElem?_append_right he.ge, he, Nat.sub_self]
    rfl
  change (closedGates C fresh)[u.val]? = _ at hf
  rw [List.getElem?_eq_getElem u.isLt] at hf
  exact Option.some.inj hf

theorem closedVoteLine_last {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    {plan : Program levelledVoteSignature C.1 (closedGates C fresh).length}
    {u : Fin (closedGates C fresh).length}
    (hc : (plan.lines u).code = closedGateCode (closedGates C fresh) C.1 ((closedGates C fresh).get u))
    (hu : u.val + 1 = (closedGates C fresh).length) :
    plan.lines u =
      closedUnaryLine (closedLiveWire fresh (C.2.outputs 0) (closedOutputCone_output C)) := by
  apply closed_line_eq_of_code_eq
  rw [hc, closedGate_last hu, closedUnaryLine_code, closedLiveWire_code]
  rfl

theorem closedVote_value_liveWire {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    {plan : Program levelledVoteSignature C.1 (closedGates C fresh).length}
    (hcode : ∀ u, (plan.lines u).code = closedGateCode (closedGates C fresh) C.1 ((closedGates C fresh).get u))
    (bits : Fin C.1 → Bool) (w : Wire C.1 C.2.size) (hw : w ∈ P2.closedOutputCone C) :
    plan.trace levelledVoteInterpretation bits (closedLiveWire fresh w hw) =
      C.2.program.trace nandInterpretation bits w := by
  suffices h : ∀ k (w : Wire C.1 C.2.size) (hw : w ∈ P2.closedOutputCone C), w.toNat = k →
      plan.trace levelledVoteInterpretation bits (closedLiveWire fresh w hw) =
        C.2.program.trace nandInterpretation bits w by
    exact h _ w hw rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hw hk
    cases w with
    | input i =>
      cases hf : fresh i
      · rw [closedLiveWire_input_false hw hf]
        rfl
      · obtain ⟨u, hu, hstage⟩ := closedLiveWire_input_true hw hf
        rw [hu, Program.trace_gate, closedVoteLine_initial (hcode u) hstage]
        rfl
    | gate g =>
      obtain ⟨u, hu, hstage⟩ := closedLiveWire_gate fresh hw
      have he (i : Fin 2) :
          plan.trace levelledVoteInterpretation bits
              (closedLiveWire fresh ((C.2.program.lines g).wires i) (closedOutputCone_operand C hw i)) =
            C.2.program.trace nandInterpretation bits ((C.2.program.lines g).wires i) := by
        apply ih _ ((closed_original_operand_lt C g i).trans_eq hk)
        rfl
      rw [hu, Program.trace_gate, closedVoteLine_nand (hcode u) hw hstage, Program.trace_gate]
      have hcase (x y : Wire C.1 (closedGates C fresh).length) :
          Fin.cases x (fun _ => y) (1 : Fin 2) = y := rfl
      simp only [closedBinaryLine, levelledVoteInterpretation, nandInterpretation,
        Fin.cases_zero, hcase]
      rw [he 0, he 1]

theorem closedVote_value_last {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    {plan : Program levelledVoteSignature C.1 (closedGates C fresh).length}
    (hcode : ∀ u, (plan.lines u).code = closedGateCode (closedGates C fresh) C.1 ((closedGates C fresh).get u))
    (bits : Fin C.1 → Bool) {out : Fin (closedGates C fresh).length}
    (hout : out.val + 1 = (closedGates C fresh).length) :
    plan.trace levelledVoteInterpretation bits (.gate out) = C.eval bits := by
  rw [Program.trace_gate, closedVoteLine_last (hcode out) hout]
  exact closedVote_value_liveWire hcode bits (C.2.outputs 0) (closedOutputCone_output C)

private theorem closedVote_path {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    {plan : Program levelledVoteSignature C.1 (closedGates C fresh).length}
    (hcode : ∀ u, (plan.lines u).code = closedGateCode (closedGates C fresh) C.1 ((closedGates C fresh).get u))
    {w v : Wire C.1 C.2.size} (path : Relation.ReflTransGen (ClosedWireOperand C) w v)
    (hv : v ∈ P2.closedOutputCone C) (hw : w ∈ P2.closedOutputCone C)
    {u : Fin (closedGates C fresh).length} (hu : closedLiveWire fresh w hw = .gate u) :
    ∃ target, closedLiveWire fresh v hv = .gate target ∧
      Relation.ReflTransGen (LaneVotes.IsGateOperand plan) u target := by
  induction path with
  | refl => exact ⟨u, hu, Relation.ReflTransGen.refl⟩
  | @tail prev next _ edge ih =>
    obtain ⟨g, rfl, i, rfl⟩ := edge
    obtain ⟨source, hfrom, hp⟩ := ih (closedOutputCone_operand C hv i)
    obtain ⟨dest, hto, hstage⟩ := closedLiveWire_gate fresh hv
    refine ⟨dest, hto, hp.tail ?_⟩
    unfold LaneVotes.IsGateOperand
    rw [closedVoteLine_nand (hcode dest) hv hstage]
    fin_cases i
    · exact ⟨(0 : Fin 2), hfrom⟩
    · exact ⟨(1 : Fin 2), hfrom⟩

theorem closedVote_outputCone {C : BooleanCircuit} {fresh : Fin C.1 → Bool}
    {plan : Program levelledVoteSignature C.1 (closedGates C fresh).length}
    (hcode : ∀ u, (plan.lines u).code = closedGateCode (closedGates C fresh) C.1 ((closedGates C fresh).get u))
    {out : Fin (closedGates C fresh).length}
    (hout : out.val + 1 = (closedGates C fresh).length) :
    LaneVotes.outputCone plan out = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro u
  simp only [LaneVotes.outputCone, Finset.mem_filter, Finset.mem_univ, true_and]
  have reaches (w : Wire C.1 C.2.size) (hw : w ∈ P2.closedOutputCone C)
      (hu : closedLiveWire fresh w hw = .gate u) :
      Relation.ReflTransGen (LaneVotes.IsGateOperand plan) u out := by
    obtain ⟨target, ht, hpath⟩ := closedVote_path hcode
      (closedOutputCone_path C hw) (closedOutputCone_output C) hw hu
    apply hpath.tail
    unfold LaneVotes.IsGateOperand
    rw [closedVoteLine_last (hcode out) hout]
    exact ⟨(0 : Fin 1), ht⟩
  rcases mem_closedGates.mp (List.get_mem _ u) with ⟨i, hi, _, he⟩ | ⟨g, hg, he⟩ | he
  · exact reaches (.input i) hi (closedLiveWire_matches_stage hi (by rw [he]; rfl))
  · exact reaches (.gate g) hg (closedLiveWire_matches_stage hg (by rw [he]; rfl))
  · have hi := closedGateIndex_eq u
    have ho := closedGateIndex_eq out
    rw [he, ← closedGate_last hout] at hi
    have heq : u = out := Fin.ext (hi.symm.trans ho)
    rw [heq]

end LevelledHE.Lib.GClosed
end
