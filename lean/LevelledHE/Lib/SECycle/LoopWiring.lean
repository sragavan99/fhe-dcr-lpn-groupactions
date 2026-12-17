module

public import LevelledHE.Lib.SECycle.ExactView
public import LevelledHE.Lib.SECycle.Wiring
import Mathlib.Data.List.FinRange

@[expose] public section

namespace LevelledHE.Lib.SECycle

private theorem fixedWiring_reverse (n : ℕ) : SE.IsFixedWiring n n List.reverse := by
  refine ⟨fun i => .inr i.rev, fun w hw => ?_⟩
  apply List.ext_getElem
  · simp only [List.length_reverse, List.length_ofFn, hw]
  · intro i hi hi'
    have hix : i < w.length := by simpa only [List.length_reverse] using hi
    have hn : n - (i + 1) < w.length := by omega
    simp only [List.getElem_reverse, List.getElem_ofFn]
    change w[w.length - 1 - i]'(by omega) =
      w.getD ((⟨i, by omega⟩ : Fin n).rev.val) false
    rw [Fin.val_rev]
    change w[w.length - 1 - i]'(by omega) = w.getD (n - (i + 1)) false
    rw [List.getD_eq_getElem _ _ hn]
    congr 1
    omega

private theorem fixedWiring_flatMap {α : Type} {n k : ℕ} (xs : List α) (f : α → List Bool → List Bool)
    (hf : ∀ a ∈ xs, SE.IsFixedWiring n k (f a)) :
    SE.IsFixedWiring n (k * xs.length) (fun w => xs.flatMap fun a => f a w) := by
  induction xs with
  | nil => simpa using fixedWiring_const n []
  | cons a xs ih =>
    have hh := fixedWiring_append (hf a List.mem_cons_self)
      (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))
    simpa only [List.length_cons, Nat.mul_succ, Nat.add_comm (k * xs.length) k, List.flatMap_cons] using hh

private theorem take_flatMap_block {α : Type} (f : α → List Bool) (k : ℕ)
    (hf : ∀ a, (f a).length = k) (xs : List α) (tail : List Bool) (j : ℕ) (hj : j < xs.length) :
    ((((xs.flatMap f) ++ tail).drop (k * j)).take k) = f xs[j] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.flatMap_cons, List.append_assoc, Nat.mul_zero, List.drop_zero]
      exact List.take_left' (hf a)
    | succ j =>
      have h := ih j (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hj)
      simp only [List.getElem_cons_succ, List.flatMap_cons, List.append_assoc, Nat.mul_succ]
      rw [Nat.add_comm (k * j) k, ← List.drop_drop, List.drop_left' (hf a)]
      exact h

private theorem writeBits_widen (t N : ℕ) (hN : N < 2 ^ (2 * t)) :
    writeBits (4 * t) N = writeBits (2 * t) N ++ List.replicate (2 * t) false := by
  rw [show 4 * t = 2 * t + 2 * t by omega]
  unfold writeBits
  rw [← List.ofFn_const, ← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left]
  · rw [Fin.append_right]
    change N.testBit (2 * t + j.val) = false
    exact Nat.testBit_lt_two_pow (hN.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))

private def reverseResidueBlocks (start t count : ℕ) (w : List Bool) : List Bool :=
  (List.finRange count).flatMap fun j => ((w.drop (start + 4 * t * j.val)).take (4 * t)).reverse

private theorem fixedWiring_reverseResidueBlocks (n start t count : ℕ) (h : start + 4 * t * count ≤ n) :
    SE.IsFixedWiring n (4 * t * count) (reverseResidueBlocks start t count) := by
  have hblock (j : Fin count) : SE.IsFixedWiring n (4 * t)
      (fun w => ((w.drop (start + 4 * t * j.val)).take (4 * t)).reverse) := by
    have hj := Nat.mul_le_mul_left (4 * t) j.isLt
    rw [Nat.mul_succ] at hj
    exact fixedWiring_comp (fixedWiring_slice n (start + 4 * t * j.val) (4 * t) (by omega))
      (fixedWiring_reverse (4 * t))
  change SE.IsFixedWiring n (4 * t * count)
    (fun w => (List.finRange count).flatMap fun j => ((w.drop (start + 4 * t * j.val)).take (4 * t)).reverse)
  simpa only [List.length_finRange] using
    fixedWiring_flatMap (List.finRange count) _ (fun j _ => hblock j)

private theorem reverseResidueBlocks_flatMap (pref : List Bool) (t : ℕ) (xs : List ℕ) (rev : Bool) :
    let field := fun x => if rev then (writeBits (4 * t) x).reverse else writeBits (4 * t) x
    let opposite := fun x => if rev then writeBits (4 * t) x else (writeBits (4 * t) x).reverse
    reverseResidueBlocks pref.length t xs.length (pref ++ xs.flatMap field) = xs.flatMap opposite := by
  let field := fun x : ℕ => if rev then (writeBits (4 * t) x).reverse else writeBits (4 * t) x
  let opposite := fun x : ℕ => if rev then writeBits (4 * t) x else (writeBits (4 * t) x).reverse
  have hf (a : ℕ) : (field a).length = 4 * t := by
    cases rev <;> simp [field, Sanity.Levelled.length_writeBits]
  have hopp (a : ℕ) : (field a).reverse = opposite a := by cases rev <;> simp [field, opposite]
  change reverseResidueBlocks pref.length t xs.length (pref ++ xs.flatMap field) = xs.flatMap opposite
  unfold reverseResidueBlocks
  conv_rhs => rw [← List.ofFn_getElem (xs := xs), List.ofFn_eq_map, List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  rw [← List.drop_drop, List.drop_left]
  have ht := take_flatMap_block field (4 * t) hf xs [] j.val j.isLt
  rw [List.append_nil] at ht
  rw [ht, hopp]

private def viewResidues (v : SE.KeyCycleView) : List ℕ :=
  [v.publicData.g, v.publicData.h] ++ v.table.flatMap (fun c => [c.1, c.2]) ++ [v.challenge.1, v.challenge.2]

private theorem length_viewResidues (v : SE.KeyCycleView) :
    (viewResidues v).length = 4 + 2 * v.table.length := by
  have ht (rows : List SE.Pair) : (rows.flatMap (fun c => [c.1, c.2])).length = 2 * rows.length := by
    induction rows with
    | nil => rfl
    | cons a rows ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  simp only [viewResidues, List.length_append, ht, List.length_cons, List.length_nil]
  omega

private theorem bigEndian_viewResidues (t : ℕ) (v : SE.KeyCycleView) :
    SE.encKeyCycleBigEndian t v = (writeBits (2 * t) v.publicData.N).reverse ++
      (viewResidues v).flatMap (fun x => (writeBits (4 * t) x).reverse) := by
  simp only [SE.encKeyCycleBigEndian, viewResidues, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.flatMap_assoc, List.append_assoc]

private theorem littleEndian_viewResidues (t : ℕ) (v : SE.KeyCycleView) :
    SE.encKeyCycleView t v = writeBits (4 * t) v.publicData.N ++ (viewResidues v).flatMap (writeBits (4 * t)) := by
  simp only [SE.encKeyCycleView, SE.publicResiduesWord, SE.pairWord, viewResidues, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_assoc, List.append_assoc]
  rfl

/-- Reuse the fixed slicing and concatenation maps to reverse each residue and
add or delete the high zero half of the modulus word. -/
theorem keyCycle_endian_wiring (t J : ℕ) :
    let bigWidth := 18 * t + 8 * t * J
    let littleWidth := SE.keyCycleViewWidth t J
    ∃ toLittle toBig : List Bool → List Bool,
      SE.IsFixedWiring bigWidth littleWidth toLittle ∧ SE.IsFixedWiring littleWidth bigWidth toBig ∧
      ∀ view : SE.KeyCycleView, view.table.length = J → view.publicData.N < 2 ^ (2 * t) →
        toLittle (SE.encKeyCycleBigEndian t view) = SE.encKeyCycleView t view ∧
        toBig (SE.encKeyCycleView t view) = SE.encKeyCycleBigEndian t view := by
  let count := 4 + 2 * J
  let big := 18 * t + 8 * t * J
  let little := SE.keyCycleViewWidth t J
  let toLittle := fun w : List Bool => (w.take (2 * t)).reverse ++ List.replicate (2 * t) false ++
    reverseResidueBlocks (2 * t) t count w
  let toBig := fun w : List Bool => (w.take (2 * t)).reverse ++ reverseResidueBlocks (4 * t) t count w
  have hbig : 2 * t + 4 * t * count = big := by unfold count big; ring
  have hlittle : 4 * t + 4 * t * count = little := by unfold count little SE.keyCycleViewWidth; ring
  have hrev (n : ℕ) (h : 2 * t ≤ n) := fixedWiring_comp (fixedWiring_take n (2 * t) h) (fixedWiring_reverse (2 * t))
  have hzero : SE.IsFixedWiring big (2 * t) (fun _ => List.replicate (2 * t) false) := by
    simpa only [List.length_replicate] using fixedWiring_const big (List.replicate (2 * t) false)
  refine ⟨toLittle, toBig, ?_, ?_, ?_⟩
  · have h := fixedWiring_append (fixedWiring_append (hrev big (by omega)) hzero)
      (fixedWiring_reverseResidueBlocks big (2 * t) t count hbig.le)
    convert h using 1
    · omega
    · rfl
  · have h := fixedWiring_append (hrev little (by omega))
      (fixedWiring_reverseResidueBlocks little (4 * t) t count hlittle.le)
    change SE.IsFixedWiring little big toBig
    simpa only [hbig, toBig, Function.comp_apply] using h
  · intro v hJ hN
    let ws := viewResidues v
    let N₂ := writeBits (2 * t) v.publicData.N
    let N₄ := writeBits (4 * t) v.publicData.N
    have hw : ws.length = count := by simp only [ws, length_viewResidues, hJ, count]
    have hN₂ : N₂.length = 2 * t := Sanity.Levelled.length_writeBits _ _
    have hN₄ : N₄.length = 4 * t := Sanity.Levelled.length_writeBits _ _
    have hwide : N₄ = N₂ ++ List.replicate (2 * t) false := writeBits_widen t v.publicData.N hN
    rw [bigEndian_viewResidues, littleEndian_viewResidues]
    have hlt := reverseResidueBlocks_flatMap N₂.reverse t ws true
    simp only [List.length_reverse, hN₂, hw, ite_true] at hlt
    have hbig := reverseResidueBlocks_flatMap N₄ t ws false
    simp only [hN₄, hw, Bool.false_eq_true, ite_false] at hbig
    constructor
    · change ((N₂.reverse ++ ws.flatMap (fun x => (writeBits (4 * t) x).reverse)).take (2 * t)).reverse ++
        List.replicate (2 * t) false ++ reverseResidueBlocks (2 * t) t count
        (N₂.reverse ++ ws.flatMap (fun x => (writeBits (4 * t) x).reverse)) = N₄ ++ ws.flatMap (writeBits (4 * t))
      rw [List.take_left' (by simpa only [List.length_reverse] using hN₂), List.reverse_reverse, hlt, hwide]
    · change ((N₄ ++ ws.flatMap (writeBits (4 * t))).take (2 * t)).reverse ++ reverseResidueBlocks (4 * t) t count
        (N₄ ++ ws.flatMap (writeBits (4 * t))) = N₂.reverse ++ ws.flatMap (fun x => (writeBits (4 * t) x).reverse)
      rw [hbig, hwide, List.append_assoc, List.take_left' hN₂]

private def permuteTable (t J : ℕ) (indices : List ℕ) (w : List Bool) : List Bool :=
  w.take (12 * t) ++ (indices.flatMap fun j => (w.drop (12 * t + 8 * t * j)).take (8 * t)) ++
    w.drop (12 * t + 8 * t * J)

private theorem fixedWiring_permuteTable {t J : ℕ} (indices : List ℕ) (hlen : indices.length = J)
    (hi : ∀ j ∈ indices, j < J) :
    SE.IsFixedWiring (SE.keyCycleViewWidth t J) (SE.keyCycleViewWidth t J) (permuteTable t J indices) := by
  let width := SE.keyCycleViewWidth t J
  have hs : SE.IsFixedWiring width (8 * t * indices.length)
      (fun w => indices.flatMap fun j => (w.drop (12 * t + 8 * t * j)).take (8 * t)) := by
    apply fixedWiring_flatMap
    intro j hj
    apply fixedWiring_slice
    have ht := Nat.mul_le_mul_left (8 * t) (hi j hj)
    rw [Nat.mul_succ] at ht
    unfold width SE.keyCycleViewWidth
    omega
  have h := fixedWiring_append (fixedWiring_append (fixedWiring_take width (12 * t) (by unfold width SE.keyCycleViewWidth; omega)) hs)
    (fixedWiring_drop width (12 * t + 8 * t * J))
  convert h using 1
  · unfold width SE.keyCycleViewWidth
    rw [hlen]
    omega
  · rfl

private theorem permuteTable_on_view {α : Type} [BEq α] [LawfulBEq α] (t : ℕ)
    (xs ys : List α) (hmem : ∀ y ∈ ys, y ∈ xs) (table : α → SE.Pair) (pub : SE.PublicData) (c : SE.Pair) :
    permuteTable t xs.length (ys.map fun y => xs.idxOf y) (SE.encKeyCycleView t ⟨pub, xs.map table, c⟩) =
      SE.encKeyCycleView t ⟨pub, ys.map table, c⟩ := by
  let p := SE.publicResiduesWord t pub
  let f := fun x => SE.pairWord t (table x)
  let tail := SE.pairWord t c
  have hf (x : α) : (f x).length = 8 * t := length_pairWord _ _
  have hp : p.length = 12 * t := length_publicResiduesWord _ _
  have hpt : (p ++ xs.flatMap f).length = 12 * t + 8 * t * xs.length := by
    change (p ++ xs.flatMap (fun x => SE.pairWord t (table x))).length = _
    rw [← List.flatMap_map, List.length_append, hp, length_tableWord, List.length_map]
  have hfmap : (ys.flatMap fun y => ((((xs.flatMap f) ++ tail).drop (8 * t * xs.idxOf y)).take (8 * t))) =
      ys.flatMap f := by
    apply List.flatMap_congr
    intro y hy
    have hy' := List.idxOf_lt_length_of_mem (hmem y hy)
    rw [take_flatMap_block f (8 * t) hf xs tail _ hy', List.getElem_idxOf hy']
  simp only [SE.encKeyCycleView, List.flatMap_map]
  change permuteTable t xs.length (ys.map fun y => xs.idxOf y) ((p ++ xs.flatMap f) ++ tail) =
    (p ++ ys.flatMap f) ++ tail
  unfold permuteTable
  rw [List.drop_left' hpt, List.append_assoc p (xs.flatMap f) tail, List.take_left' hp, List.flatMap_map]
  simp only [← List.append_assoc]
  congr 1
  congr 1
  rw [← hfmap]
  apply List.flatMap_congr
  intro y _
  rw [← List.drop_drop, List.append_assoc p (xs.flatMap f) tail, List.drop_left' hp]

/-- The dictionary permutation is implemented by selecting the same fixed-width row
at its index in the input list. No arithmetic on the row payload is needed. -/
theorem keyCycle_dictionary_wiring (π : SE.TransitionParams) :
    let width := SE.keyCycleViewWidth π.t (SE.numMonomials π)
    ∃ toMaskOrder toSizeOrder : List Bool → List Bool,
      SE.IsFixedWiring width width toMaskOrder ∧ SE.IsFixedWiring width width toSizeOrder ∧
      ∀ (pub : SE.PublicData) (table : Finset (SE.Var π) → SE.Pair) (challenge : SE.Pair),
        let sizeWord := SE.encKeyCycleView π.t ⟨pub, (SE.dictionaryList π).map table, challenge⟩
        let maskWord := SE.encKeyCycleView π.t ⟨pub, (SE.keyCycleDictionaryByMask π).map table, challenge⟩
        toMaskOrder sizeWord = maskWord ∧ toSizeOrder maskWord = sizeWord := by
  classical
  let J := SE.numMonomials π
  let xs := SE.dictionaryList π
  let ys := SE.keyCycleDictionaryByMask π
  let toMask := permuteTable π.t J (ys.map fun y => xs.idxOf y)
  let toSize := permuteTable π.t J (xs.map fun x => ys.idxOf x)
  have hperm : ys.Perm xs := List.perm_insertionSort _ _
  have hxs : xs.length = J := length_dictionaryList π
  have hys : ys.length = J := hperm.length_eq.trans hxs
  have hidx {ls rs : List (Finset (SE.Var π))} (h : ∀ r ∈ rs, r ∈ ls) (hlen : ls.length = J) :
      ∀ j ∈ rs.map (fun r => ls.idxOf r), j < J := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
    rw [← hlen]
    exact List.idxOf_lt_length_of_mem (h r hr)
  refine ⟨toMask, toSize, ?_, ?_, ?_⟩
  · exact fixedWiring_permuteTable _ (by simpa only [List.length_map] using hys) (hidx hperm.subset hxs)
  · exact fixedWiring_permuteTable _ (by simpa only [List.length_map] using hxs) (hidx hperm.symm.subset hys)
  · intro pub table c
    constructor
    · simpa only [hxs, toMask] using permuteTable_on_view π.t xs ys hperm.subset table pub c
    · simpa only [hys, toSize] using permuteTable_on_view π.t ys xs hperm.symm.subset table pub c

end LevelledHE.Lib.SECycle

end
