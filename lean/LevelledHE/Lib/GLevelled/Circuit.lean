module

public import LevelledHE.Defs.G.LevelledCircuit
public import LevelledHE.Lib.Lanes.Nodes
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import Mathlib.Data.List.Sort

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open Cslib.Circuits
open G
open P2 (BooleanCircuit)

private def liveStep (C : BooleanCircuit) (live : List ℕ) (i : Fin C.2.size) : List ℕ :=
  if live.contains (C.1 + i.val) then
    live ++ (C.2.program.lines i).code.2
  else live

private theorem mem_liveStep_of_mem (C : BooleanCircuit) {live : List ℕ} (i : Fin C.2.size)
    {w : ℕ} (hw : w ∈ live) : w ∈ liveStep C live i := by
  unfold liveStep
  split
  · exact List.mem_append_left _ hw
  · exact hw

private theorem mem_foldl_live_of_mem (C : BooleanCircuit) (indices : List (Fin C.2.size))
    {live : List ℕ} {w : ℕ} (hw : w ∈ live) : w ∈ indices.foldl (liveStep C) live := by
  induction indices generalizing live with
  | nil => exact hw
  | cons i indices ih =>
    exact ih (mem_liveStep_of_mem C i hw)

private theorem mem_wireCode_lt (C : BooleanCircuit) (i : Fin C.2.size)
    {w : ℕ} (hw : w ∈ (C.2.program.lines i).code.2) : w < C.1 + i.val := by
  have hi : i.val < C.2.program.code.length := by
    rw [Program.length_code]
    exact i.isLt
  have hCode := ((Program.isSome_ofCode_iff (σ := nandSignature)
    (n := C.1) (gates := C.2.program.code)).mp (by rw [Program.ofCode_code]; rfl)).getElem
    i.val hi
  have he : C.2.program.code[i.val] = (C.2.program.lines i).code := by
    simpa only [List.getD_eq_getElem _ _ hi] using C.2.program.getD_code i ((C.2.program.lines i).code)
  rw [he] at hCode
  simpa only [Nat.add_zero] using hCode.2 _ hw

private theorem mem_foldl_live_iff_of_ge (C : BooleanCircuit) (indices : List (Fin C.2.size))
    {live : List ℕ} {w : ℕ} (h : ∀ j ∈ indices, C.1 + j.val ≤ w) :
    w ∈ indices.foldl (liveStep C) live ↔ w ∈ live := by
  induction indices generalizing live with
  | nil => rfl
  | cons j indices ih =>
    rw [List.foldl_cons, ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    unfold liveStep
    split
    · rw [List.mem_append]
      have hn : w ∉ (C.2.program.lines j).code.2 :=
        fun hw => (Nat.not_lt_of_ge (h j (List.mem_cons_self ..))) (mem_wireCode_lt C j hw)
      simp only [hn, or_false]
    · rfl

private theorem reverse_finRange_descending {n : ℕ} :
    (List.finRange n).reverse.Pairwise (fun i j => j.val < i.val) := by
  rw [List.pairwise_reverse, List.pairwise_iff_getElem]
  simp only [List.getElem_finRange]
  exact fun _ _ _ _ h => h

theorem live_output (C : BooleanCircuit) : (outWire C.2).toNat ∈ P2.levelledLiveWires C :=
  mem_foldl_live_of_mem C _ (List.mem_singleton_self _)

theorem live_operand (C : BooleanCircuit) {i : Fin C.2.size}
    (hi : (Wire.gate i : Wire C.1 C.2.size).toNat ∈ P2.levelledLiveWires C)
    (j : Fin 2) : ((C.2.program.lines i).wires j).toNat ∈ P2.levelledLiveWires C := by
  let indices := (List.finRange C.2.size).reverse
  have himem : i ∈ indices := by simp [indices]
  obtain ⟨before, after, hsplit⟩ := List.append_of_mem himem
  have horder : (before ++ i :: after).Pairwise (fun i j => j.val < i.val) :=
    hsplit ▸ reverse_finRange_descending
  have htrail : ∀ g ∈ after, C.1 + g.val ≤ C.1 + i.val :=
    fun g hg => Nat.add_le_add_left
      (((List.pairwise_cons.mp (List.pairwise_append.mp horder).2.1).1 g hg).le) _
  change C.1 + i.val ∈ indices.foldl (liveStep C) _ at hi
  rw [hsplit, List.foldl_append, List.foldl_cons, mem_foldl_live_iff_of_ge C after htrail] at hi
  have hBefore := (mem_foldl_live_iff_of_ge C [i] (fun k hk => by
    simp only [List.mem_singleton] at hk
    rw [hk])).mp hi
  have hContains : ((before.foldl (liveStep C) [(outWire C.2).toNat]).contains
      (C.1 + i.val)) = true := List.contains_iff_mem.mpr hBefore
  change _ ∈ indices.foldl (liveStep C) _
  rw [hsplit, List.foldl_append, List.foldl_cons]
  apply mem_foldl_live_of_mem
  simp only [liveStep, hContains, ite_true, eq_self]
  exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)

private def consumerStep (C : BooleanCircuit) (live : List ℕ) (w : Wire C.1 C.2.size)
    (highest : ℕ) (i : Fin C.2.size) : ℕ :=
  if live.contains (C.1 + i.val) && ((C.2.program.lines i).code.2).contains w.toNat then
    max highest (layerOf C.2 (.gate i))
  else highest

private theorem le_foldl_consumer (C : BooleanCircuit) (live : List ℕ) (w : Wire C.1 C.2.size)
    (indices : List (Fin C.2.size)) (highest : ℕ) :
    highest ≤ indices.foldl (consumerStep C live w) highest := by
  induction indices generalizing highest with
  | nil => exact le_rfl
  | cons i indices ih =>
    apply Nat.le_trans _ (ih (consumerStep C live w highest i))
    unfold consumerStep
    split
    · exact le_max_left _ _
    · exact le_rfl

private theorem consumer_le_top (C : BooleanCircuit) {i : Fin C.2.size}
    (hi : (Wire.gate i : Wire C.1 C.2.size).toNat ∈ P2.levelledLiveWires C) (a : Fin 2) :
    layerOf C.2 (.gate i) ≤
      P2.levelledTopConsumer C (P2.levelledLiveWires C) ((C.2.program.lines i).wires a) := by
  let w := (C.2.program.lines i).wires a
  let live := P2.levelledLiveWires C
  let indices := List.finRange C.2.size
  obtain ⟨before, after, hsplit⟩ := List.append_of_mem (show i ∈ indices by simp [indices])
  have hLive : live.contains (C.1 + i.val) = true := List.contains_iff_mem.mpr hi
  have hUses : ((C.2.program.lines i).code.2).contains w.toNat = true :=
    List.contains_iff_mem.mpr (List.mem_ofFn.mpr ⟨a, rfl⟩)
  change layerOf C.2 (.gate i) ≤ indices.foldl (consumerStep C live w) 0
  rw [hsplit, List.foldl_append, List.foldl_cons]
  refine Nat.le_trans ?_ (le_foldl_consumer C live w _ _)
  simp only [consumerStep, hLive, hUses, Bool.and_self, ite_true, eq_self, le_max_right]

private def layerTest (C : BooleanCircuit) (k : ℕ) (w : Wire C.1 C.2.size) : Bool :=
  let live := P2.levelledLiveWires C
  let start := layerOf C.2 w
  let kept := match w with
    | .input _ => true
    | .gate _ => live.contains w.toNat
  kept && (k == start || (decide (start < k) &&
    (decide (k < P2.levelledTopConsumer C live w) || w.toNat == (outWire C.2).toNat)))

private def layerNodes (C : BooleanCircuit) (k : ℕ) : List (LevelledNode C) :=
  (wireList C.2).filterMap fun w => if layerTest C k w then some (k, w) else none

private theorem mem_layerNodes_iff (C : BooleanCircuit) (i k : ℕ) (w : Wire C.1 C.2.size) :
    (i, w) ∈ layerNodes C k ↔ i = k ∧ layerTest C k w = true := by
  simp only [layerNodes, List.mem_filterMap]
  constructor
  · rintro ⟨u, _, hu⟩
    split at hu
    · rename_i h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
      exact ⟨rfl, h⟩
    · contradiction
  · rintro ⟨rfl, hw⟩
    exact ⟨w, Lib.Lanes.mem_wireList C.2 w, by simp only [hw, ite_true, eq_self]⟩

theorem mem_levelledNodes_iff (C : BooleanCircuit) (L k : ℕ) (w : Wire C.1 C.2.size) :
    (k, w) ∈ G.levelledNodes C L ↔
      k ≤ L ∧ w.toNat ∈ P2.levelledLiveWires C ∧
      (k = layerOf C.2 w ∨ (layerOf C.2 w < k ∧
        (k < P2.levelledTopConsumer C (P2.levelledLiveWires C) w ∨ w = outWire C.2))) := by
  change (k, w) ∈ ((List.range (L + 1)).flatMap (layerNodes C)).filter
    (fun u => (P2.levelledLiveWires C).contains u.2.toNat) ↔ _
  simp only [List.mem_filter, List.contains_iff_mem, List.mem_flatMap, List.mem_range,
    mem_layerNodes_iff]
  have hcollapse : (∃ i < L + 1, k = i ∧ layerTest C i w = true) ↔
      k ≤ L ∧ layerTest C k w = true := by
    constructor
    · rintro ⟨i, hi, rfl, ht⟩
      exact ⟨by omega, ht⟩
    · rintro ⟨hk, ht⟩
      exact ⟨k, by omega, rfl, ht⟩
  rw [hcollapse]
  have hwire : w.toNat = (outWire C.2).toNat ↔ w = outWire C.2 :=
    Wire.toNat_injective.eq_iff
  cases w <;> simp only [layerTest, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, hwire, List.contains_iff_mem, true_and] <;> tauto

theorem levelledNodes_layer_le {C : BooleanCircuit} {L : ℕ} {node : LevelledNode C}
    (h : node ∈ G.levelledNodes C L) : node.1 ≤ L :=
  ((mem_levelledNodes_iff C L node.1 node.2).mp h).1

theorem levelledNodes_wire_le {C : BooleanCircuit} {L : ℕ} {node : LevelledNode C}
    (h : node ∈ G.levelledNodes C L) : layerOf C.2 node.2 ≤ node.1 := by
  rcases ((mem_levelledNodes_iff C L node.1 node.2).mp h).2.2 with he | hl
  · exact he.ge
  · exact hl.1.le

theorem levelledNodes_input {C : BooleanCircuit} {L : ℕ} {node : LevelledNode C}
    (h : node ∈ G.levelledNodes C L) (hzero : node.1 = 0) :
    ∃ i : Fin C.1, node.2 = .input i := by
  have hle := levelledNodes_wire_le h
  rw [hzero] at hle
  cases hw : node.2 with
  | input i => exact ⟨i, rfl⟩
  | gate i =>
    rw [hw] at hle
    exact (Nat.not_lt_of_ge hle (C.2.program.depths_pos i)).elim

theorem levelledOutput_mem (C : BooleanCircuit) (L : ℕ) (depth : C.depth ≤ L) :
    P2.levelledOutput C L ∈ G.levelledNodes C L := by
  apply (mem_levelledNodes_iff C L L (outWire C.2)).mpr
  refine ⟨le_rfl, live_output C, ?_⟩
  have hle : layerOf C.2 (outWire C.2) ≤ L := by
    rcases (Lib.Lanes.outWire_isNode C.2 depth).2.2 with he | hl | hl
    · exact he.ge
    · exact hl.1.le
    · exact hl.2.le
  exact (eq_or_lt_of_le hle).elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h, Or.inr rfl⟩)

theorem levelledOperand_mem {C : BooleanCircuit} {L : ℕ} {node operand : LevelledNode C}
    (h : node ∈ G.levelledNodes C L) (hp : 0 < node.1)
    (ho : operand ∈ P2.levelledOperandNodes C node) :
    operand ∈ G.levelledNodes C L := by
  rcases node with ⟨k, w⟩
  rcases List.mem_map.mp ho with ⟨x, hx, rfl⟩
  obtain ⟨hk, hlive, hcase⟩ := (mem_levelledNodes_iff C L k w).mp h
  apply (mem_levelledNodes_iff C L (k - 1) x).mpr
  refine ⟨by omega, ?_⟩
  have ident (hstart : layerOf C.2 w < k) (hw : x = w) :
      x.toNat ∈ P2.levelledLiveWires C ∧
      (k - 1 = layerOf C.2 x ∨ layerOf C.2 x < k - 1 ∧
        (k - 1 < P2.levelledTopConsumer C (P2.levelledLiveWires C) x ∨ x = outWire C.2)) := by
    subst x
    refine ⟨hlive, ?_⟩
    rcases hcase with he | ⟨_, hchain⟩
    · omega
    · exact (eq_or_lt_of_le (show layerOf C.2 w ≤ k - 1 by omega)).elim
        (fun e => Or.inl e.symm)
        (fun l => Or.inr ⟨l, hchain.imp (fun q => by omega) id⟩)
  cases w with
  | input i =>
    exact ident (show 0 < k from hp) (List.mem_singleton.mp hx)
  | gate i =>
    by_cases hg : layerOf C.2 (.gate i) = k
    · have existsArg : ∃ a : Fin 2, (C.2.program.lines i).wires a = x := by
        have hm : x = (C.2.program.lines i).wires 0 ∨
            x = (C.2.program.lines i).wires 1 := by simpa [operandWires, hg] using hx
        exact hm.elim (fun h => ⟨0, h.symm⟩) (fun h => ⟨1, h.symm⟩)
      obtain ⟨a, rfl⟩ := existsArg
      refine ⟨live_operand C hlive a, ?_⟩
      have hd := C.2.program.wireDepths_lines_lt i a
      change layerOf C.2 ((C.2.program.lines i).wires a) < layerOf C.2 (.gate i) at hd
      have ht := consumer_le_top C hlive a
      exact (eq_or_lt_of_le (show layerOf C.2 ((C.2.program.lines i).wires a) ≤ k - 1 by
        omega)).elim (fun e => Or.inl e.symm) (fun l => Or.inr ⟨l, Or.inl (by omega)⟩)
    · exact ident (by rcases hcase with hEq | hLt <;> omega)
        (by simpa [operandWires, hg] using hx)

private theorem ordered_levelledNodes (C : BooleanCircuit) (L : ℕ) :
    (G.levelledNodes C L).Pairwise (fun u v => u.1 ≤ v.1) := by
  change (((List.range (L + 1)).flatMap (layerNodes C)).filter
    (fun u => (P2.levelledLiveWires C).contains u.2.toNat)).Pairwise _
  apply List.Pairwise.filter
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k _
    apply List.Pairwise.filterMap _ (R := fun _ _ => True)
    · intro w w' _ u hu v hv
      change (if layerTest C k w then some (k, w) else none) = some u at hu
      change (if layerTest C k w' then some (k, w') else none) = some v at hv
      split at hu <;> split at hv <;> simp_all
      subst u
      subst v
      exact le_rfl
    · exact List.pairwise_of_forall (fun _ _ => trivial)
  · apply List.Pairwise.imp (R := (· < ·))
    · intro i j hij u hu v hv
      have hUi := (mem_layerNodes_iff C u.1 i u.2).mp hu
      have hVj := (mem_layerNodes_iff C v.1 j v.2).mp hv
      omega
    · exact List.pairwise_lt_range

theorem levelledNodes_length_le (C : BooleanCircuit) (L : ℕ) :
    (G.levelledNodes C L).length ≤ (L + 1) * C.size := by
  change ((((List.range (L + 1)).flatMap (layerNodes C))).filter
    (fun u => (P2.levelledLiveWires C).contains u.2.toNat)).length ≤ _
  refine (List.length_filter_le ..).trans ?_
  rw [List.length_flatMap]
  have hLength : (wireList C.2).length = C.size := by
    simp only [wireList, List.length_append, List.length_map, List.length_finRange, BooleanCircuit.size]
  have hMap := List.sum_le_length_nsmul
    ((List.range (L + 1)).map (fun k => (layerNodes C k).length)) C.size (by
      intro m hm
      rcases List.mem_map.mp hm with ⟨k, _, rfl⟩
      rw [← hLength]
      exact List.length_filterMap_le _ _)
  simpa only [List.length_map, List.length_range, nsmul_eq_mul, Nat.cast_id] using hMap

theorem levelledNodeIndex_lt_length {C : BooleanCircuit} {L : ℕ} {node : LevelledNode C}
    (h : node ∈ G.levelledNodes C L) :
    P2.levelledNodeIndex C (G.levelledNodes C L) node < (G.levelledNodes C L).length := by
  apply List.findIdx_lt_length.mpr
  exact ⟨node, h, by simp only [beq_self_eq_true, Bool.and_self]⟩

theorem get_levelledNodeIndex {C : BooleanCircuit} {L : ℕ} {node : LevelledNode C}
    (h : node ∈ G.levelledNodes C L) :
    (G.levelledNodes C L).get ⟨P2.levelledNodeIndex C (G.levelledNodes C L) node,
      levelledNodeIndex_lt_length h⟩ = node := by
  have hFind := List.findIdx_getElem (w := levelledNodeIndex_lt_length h)
  simp only [Bool.and_eq_true, beq_iff_eq] at hFind
  exact Prod.ext hFind.1 (Wire.toNat_injective hFind.2)

theorem levelledNodeIndex_lt_of_layer_lt {C : BooleanCircuit} {L : ℕ}
    {node : LevelledNode C} (h : node ∈ G.levelledNodes C L)
    (j : Fin (G.levelledNodes C L).length)
    (hlt : node.1 < ((G.levelledNodes C L).get j).1) :
    P2.levelledNodeIndex C (G.levelledNodes C L) node < j.val := by
  let i := P2.levelledNodeIndex C (G.levelledNodes C L) node
  have hi := levelledNodeIndex_lt_length h
  have hNode := get_levelledNodeIndex h
  by_contra hn
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hn) with he | hl
  · have hf : (⟨i, hi⟩ : Fin (G.levelledNodes C L).length) = j := Fin.ext he.symm
    rw [hf] at hNode
    rw [hNode] at hlt
    exact (Nat.lt_irrefl _ hlt)
  · have hle := List.pairwise_iff_getElem.mp (ordered_levelledNodes C L)
      j.val i j.isLt hi hl
    change ((G.levelledNodes C L).get j).1 ≤
      ((G.levelledNodes C L).get ⟨i, hi⟩).1 at hle
    rw [hNode] at hle
    exact (Nat.not_lt_of_ge hle) hlt

/-- The original wire of a positive-layer operand is read from a strictly earlier slot. -/
theorem levelledOperand_index_lt {C : BooleanCircuit} {L : ℕ}
    (j : Fin (G.levelledNodes C L).length)
    (hp : 0 < ((G.levelledNodes C L).get j).1) {operand : LevelledNode C}
    (ho : operand ∈ P2.levelledOperandNodes C ((G.levelledNodes C L).get j)) :
    P2.levelledNodeIndex C (G.levelledNodes C L) operand < j.val := by
  apply levelledNodeIndex_lt_of_layer_lt (levelledOperand_mem (List.get_mem _ j) hp ho) j
  rcases List.mem_map.mp ho with ⟨w, _, rfl⟩
  exact Nat.sub_lt hp (by decide)


end LevelledHE.Lib.GLevelled
end
