module

public import LevelledHE.Defs.SE.Levelled
public import CslibFrontier.Computability.Circuit.Depth

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits
open LevelledHE.SE

variable {m : ℕ} (C : SchemeCircuit m)

private theorem fold_insert_eq_union {α : Type} [DecidableEq α] (xs : List α) (S : Finset α) :
    xs.foldl (fun s w => insert w s) S = S ∪ xs.toFinset := by
  induction xs generalizing S with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, List.toFinset_cons]
    ext w
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

private def keepStep (S : Finset (Wire m C.size)) (g : Fin C.size) : Finset (Wire m C.size) :=
  if Wire.gate g ∈ S then (SE.gateOperands C g).foldl (fun wires w => insert w wires) S else S

private theorem subset_keepStep (S : Finset (Wire m C.size)) (g : Fin C.size) :
    S ⊆ keepStep C S g := by
  unfold keepStep
  split
  · rw [fold_insert_eq_union]
    exact Finset.subset_union_left
  · exact Finset.Subset.refl S

private theorem subset_keepFold (indices : List (Fin C.size)) (S : Finset (Wire m C.size)) :
    S ⊆ indices.foldl (keepStep C) S := by
  induction indices generalizing S with
  | nil => exact Finset.Subset.refl S
  | cons g gs ih => exact (subset_keepStep C S g).trans (ih _)

private theorem wire_gate_not_operand (g h : Fin C.size) (hge : g.val ≤ h.val) :
    Wire.gate h ∉ SE.gateOperands C g := by
  intro hm
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
  exact (Nat.not_lt_of_ge hge) (C.program.lt_of_lines_wires_eq_gate g a h ha)

private theorem mem_keepFold_gate_iff (g : Fin C.size) (indices : List (Fin C.size))
    (S : Finset (Wire m C.size)) (h : ∀ i ∈ indices, i.val ≤ g.val) :
    Wire.gate g ∈ indices.foldl (keepStep C) S ↔ Wire.gate g ∈ S := by
  induction indices generalizing S with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons, ih _ (fun j hj => h j (List.mem_cons_of_mem i hj))]
    unfold keepStep
    split
    · rw [fold_insert_eq_union, Finset.mem_union, List.mem_toFinset,
        or_iff_left (wire_gate_not_operand C i g (h i List.mem_cons_self))]
    · rfl

/-- The output starts the backward sweep and remains in its result. -/
theorem outWire_kept : SE.outWire C ∈ SE.keptWires C :=
  subset_keepFold C _ _ (Finset.mem_singleton_self _)

/-- A backward sweep of the circuit order retains every operand of a retained gate.
The proof follows the reverse-order argument in Part II's `Lib.GLevelled.live_operand`. -/
theorem operand_kept {g : Fin C.size} (hg : Wire.gate g ∈ SE.keptWires C)
    {w : Wire m C.size} (hw : w ∈ SE.gateOperands C g) :
    w ∈ SE.keptWires C := by
  let indices := (List.finRange C.size).reverse
  have hmem : g ∈ indices := by simp [indices]
  obtain ⟨before, after, hsplit⟩ := List.append_of_mem hmem
  have horder : indices.Pairwise (fun i j => j.val < i.val) := by
    dsimp only [indices]
    rw [List.pairwise_reverse, List.pairwise_iff_getElem]
    simp only [List.getElem_finRange]
    exact fun _ _ _ _ h => h
  rw [hsplit] at horder
  have htrail : ∀ j ∈ g :: after, j.val ≤ g.val := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · rfl
    exact ((List.pairwise_cons.mp (List.pairwise_append.mp horder).2.1).1 j hj).le
  change Wire.gate g ∈ indices.foldl (keepStep C) {SE.outWire C} at hg
  rw [hsplit, List.foldl_append, mem_keepFold_gate_iff C g (g :: after) _ htrail] at hg
  change w ∈ indices.foldl (keepStep C) {SE.outWire C}
  rw [hsplit, List.foldl_append, List.foldl_cons]
  apply subset_keepFold
  rw [keepStep, ite_eq_left hg, fold_insert_eq_union, Finset.mem_union, List.mem_toFinset]
  exact Or.inr hw

private def topStep (w : Wire m C.size) (n : ℕ) (g : Fin C.size) : ℕ :=
  if Wire.gate g ∈ SE.keptWires C ∧ w ∈ SE.gateOperands C g then max n (SE.layerOf C (.gate g))
  else n

private theorem le_topFold (w : Wire m C.size) (indices : List (Fin C.size)) (d : ℕ) :
    d ≤ indices.foldl (topStep C w) d := by
  induction indices generalizing d with
  | nil => exact le_rfl
  | cons i indices ih =>
    apply le_trans _ (ih (topStep C w d i))
    unfold topStep
    split
    · exact le_max_left _ _
    · exact le_rfl

private theorem layer_le_topConsumer {g : Fin C.size} (hg : Wire.gate g ∈ SE.keptWires C)
    {w : Wire m C.size} (hw : w ∈ SE.gateOperands C g) :
    SE.layerOf C (.gate g) ≤ SE.topConsumer C w := by
  obtain ⟨before, after, hsplit⟩ := List.append_of_mem (List.mem_finRange g)
  change SE.layerOf C (.gate g) ≤ (List.finRange C.size).foldl (topStep C w) 0
  rw [hsplit, List.foldl_append, List.foldl_cons]
  refine le_trans ?_ (le_topFold C w after _)
  rw [topStep, ite_eq_left ⟨hg, hw⟩]
  exact le_max_right _ _

private def cost : SE.SchemeGate → ℕ
  | .const _ => 0
  | .nand | .ident => 1

private theorem gate_depth (g : Fin C.size) :
    SE.layerOf C (.gate g) = (C.program.lines g).depthWith cost (SE.layerOf C) :=
  (C.program.lines_eval (depthInterpretation cost) (fun _ => 0) g).symm

theorem layer_const {g : Fin C.size} {b : Bool} (hg : (C.program.lines g).op = .const b) :
    SE.layerOf C (.gate g) = 0 := by
  rw [gate_depth]
  unfold Line.depthWith
  generalize C.program.lines g = line at hg ⊢
  cases line with
  | mk op wires =>
    cases hg
    rfl

theorem layer_positive_of_gate (g : Fin C.size)
    (hg : (C.program.lines g).op = .nand ∨ (C.program.lines g).op = .ident) :
    0 < SE.layerOf C (.gate g) := by
  rw [gate_depth]
  unfold Line.depthWith
  rcases hg with hg | hg <;> simp only [hg, cost, Nat.zero_lt_succ]

theorem operand_layer_lt {g : Fin C.size} {w : Wire m C.size} (hw : w ∈ SE.gateOperands C g) :
    SE.layerOf C w < SE.layerOf C (.gate g) := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw
  have hc : 0 < cost (C.program.lines g).op := by
    clear hw
    revert a
    generalize (C.program.lines g).op = op
    intro a _
    cases op
    · decide
    · decide
    · exact Fin.elim0 a
  exact C.program.wireDepthsWith_lines_lt cost g hc a

/-- An original node is an input or a gate retained in the output cone. -/
def Original (w : Wire m C.size) : Prop :=
  match w with
  | .input _ => True
  | .gate g => Wire.gate g ∈ SE.keptWires C

/-- The Boolean node test decomposes into the layer limit, the retained-wire condition,
and one of the three ways a node is present at a layer. -/
theorem isNode_iff (L : ℕ) (w : Wire m C.size) (k : ℕ) :
    SE.isNode C L w k = true ↔ k ≤ L ∧
      Original C w ∧
      (k = SE.layerOf C w ∨ (SE.layerOf C w < k ∧ k < SE.topConsumer C w) ∨
        (w = SE.outWire C ∧ SE.layerOf C w < k)) := by
  cases w <;> simp only [SE.isNode, Original, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    true_and, and_assoc] <;> tauto

/-- The output node is present at the prescribed depth, including the padding identity chain. -/
theorem outWire_isNode {L : ℕ} (h : SE.schemeDepth C ≤ L) :
    SE.isNode C L (SE.outWire C) L = true := by
  apply (isNode_iff C _ _ _).2
  have hk := outWire_kept C
  have hh : SE.layerOf C (SE.outWire C) ≤ L := h
  refine ⟨le_rfl, ?_, ?_⟩
  · generalize SE.outWire C = w at hk ⊢
    cases w
    · trivial
    · exact hk
  · obtain h | h := eq_or_lt_of_le hh
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, h⟩)

/-- An operand of a present node is present one layer earlier, including when it is a
layer-zero constant or a wire on an identity chain. This follows Part I's
`Sanity.Levelled.isNode_operands`. -/
theorem operand_isNode {L k : ℕ} {w u : Wire m C.size}
    (hw : SE.isNode C L w (k + 1) = true) (hu : u ∈ SE.operandWires C w (k + 1)) :
    SE.isNode C L u k = true := by
  obtain ⟨hk, hkeep, hcase⟩ := (isNode_iff C _ _ _).1 hw
  apply (isNode_iff C _ _ _).2
  refine ⟨by omega, ?_⟩
  have hchain (hn : SE.layerOf C w ≠ k + 1) :
      Original C w ∧
        (k = SE.layerOf C w ∨ (SE.layerOf C w < k ∧ k < SE.topConsumer C w) ∨
          (w = SE.outWire C ∧ SE.layerOf C w < k)) := by
    refine ⟨hkeep, ?_⟩
    rcases hcase with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (hn h.symm).elim
    · by_cases hh : k = SE.layerOf C w
      · exact Or.inl hh
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · by_cases hh : k = SE.layerOf C w
      · exact Or.inl hh
      · exact Or.inr (Or.inr ⟨h₁, by omega⟩)
  cases w with
  | input i =>
    have he : u = .input i := by simpa only [SE.operandWires, List.mem_singleton] using hu
    subst u
    apply hchain
    change 0 ≠ k + 1
    omega
  | gate g =>
    by_cases he : SE.layerOf C (.gate g) = k + 1
    · have hread : u ∈ SE.gateOperands C g := by simpa only [SE.operandWires, he, ite_true] using hu
      have hlt := operand_layer_lt C hread
      have ht := layer_le_topConsumer C hkeep hread
      have hkept := operand_kept C hkeep hread
      refine ⟨?_, ?_⟩
      · cases u
        · trivial
        · exact hkept
      · by_cases hh : k = SE.layerOf C u
        · exact Or.inl hh
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have hu' : u = .gate g := by simpa only [SE.operandWires, he, ite_false, List.mem_singleton] using hu
      subst u
      exact hchain he

/-- Every present layer-zero bundle is a singleton, for fresh inputs and for constants. -/
theorem initial_length (p : SE.SchemeParams) (N : ℕ) (cs : List (List Bool)) (L : ℕ)
    (w : Wire m C.size) (hw : SE.isNode C L w 0 = true) :
    (SE.initialBundles p N C cs w).length = 1 := by
  obtain ⟨_, hkeep, hcase⟩ := (isNode_iff C _ _ _).1 hw
  have hz : SE.layerOf C w = 0 := by
    rcases hcase with h | ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  cases w with
  | input i => rfl
  | gate g =>
    have hkeep' : Wire.gate g ∈ SE.keptWires C := hkeep
    rw [SE.initialBundles, ite_eq_left hkeep']
    cases hg : (C.program.lines g).op with
    | const b => rfl
    | nand => exact (Nat.ne_of_gt (layer_positive_of_gate C g (Or.inl hg)) hz).elim
    | ident => exact (Nat.ne_of_gt (layer_positive_of_gate C g (Or.inr hg)) hz).elim

end LevelledHE.Lib.SELevelled

end
