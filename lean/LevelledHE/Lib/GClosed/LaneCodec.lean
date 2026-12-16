module

public import LevelledHE.Lib.GClosed.Keys
public import LevelledHE.Lib.GLevelled.WordLength

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GLevelled

private theorem flatMap_split_at {α β : Type} (xs : List α) (f : α → List β) {i : ℕ}
    (hi : i < xs.length) :
    xs.flatMap f = (xs.take i).flatMap f ++ f xs[i] ++ (xs.drop (i + 1)).flatMap f := by
  conv_lhs => rw [← List.take_append_drop i xs]
  rw [List.flatMap_append, List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc]

private theorem flatMap_drop_take {α β : Type} (xs : List α) (f : α → List β) (w : ℕ)
    (h : ∀ a ∈ xs, (f a).length = w) {i : ℕ} (hi : i < xs.length) :
    ((xs.flatMap f).drop (i * w)).take w = f xs[i] := by
  have hprefix : ((xs.take i).flatMap f).length = i * w := by
    rw [flatMap_fixed_width _ _ _ (fun a ha => h a (List.mem_of_mem_take ha)),
      List.length_take, min_eq_left hi.le]
  have hblock : (f xs[i]).length = w := h _ (List.getElem_mem hi)
  rw [flatMap_split_at xs f hi, List.append_assoc, List.drop_left' hprefix, List.take_left' hblock]

private theorem laneWord_parts {p : Grid} (lane : Lane p) :
    let head := writeBits 2 lane.theta.val ++ [lane.outcome]
    let weights := (List.ofFn fun i => writeBits (Nat.clog 2 p.Q) (lane.weights i).val).flatMap id
    let tables := (List.ofFn fun k =>
      (List.ofFn fun y => writeBits p.uBits (lane.tables k y).val).flatMap id).flatMap id
    lane.word = head ++ weights ++ tables := by
  simp only [Lane.word, List.flatten_eq_flatMap]

private theorem laneWordWeight_word {p : Grid} (lane : Lane p) (i : Fin p.b) :
    laneWordWeight p lane.word i.val = (lane.weights i).val := by
  let w := Nat.clog 2 p.Q
  let head := writeBits 2 lane.theta.val ++ [lane.outcome]
  let ws := List.ofFn fun j => writeBits w (lane.weights j).val
  have hhead : head.length = 3 := by
    simp only [head, writeBits, List.length_append, List.length_singleton, List.length_ofFn]
  have hws (word : List Bool) (h : word ∈ ws) : word.length = w := by
    rw [List.mem_ofFn] at h
    obtain ⟨j, rfl⟩ := h
    exact List.length_ofFn
  have hi : i.val < ws.length := by simp [ws]
  have hweight : ((ws.flatMap id).drop (i.val * w)).take w = writeBits w (lane.weights i).val := by
    rw [flatMap_drop_take ws id w hws hi]
    simp only [ws, id_eq, List.getElem_ofFn]
  have ht : i.val * w + w ≤ (ws.flatMap id).length := by
    rw [flatMap_fixed_width ws id w hws, show ws.length = p.b from List.length_ofFn, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  unfold laneWordWeight
  rw [laneWord_parts]
  change natOfBits (((head ++ ws.flatMap id ++ _).drop (3 + i.val * w)).take w) = _
  rw [List.append_assoc, ← List.drop_drop, List.drop_left' hhead,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length
      (by rw [List.length_drop]; omega), hweight]
  exact Sanity.Levelled.natOfBits_writeBits ((lane.weights i).isLt.trans_le (Nat.le_pow_clog (by decide) _))

private theorem laneWord_table {p : Grid} (lane : Lane p) (k : Fin p.r) (y : Fin (p.prime k)) :
    natOfBits ((lane.word.drop
      (3 + p.b * Nat.clog 2 p.Q + (p.primes.take k.val).sum * p.uBits + y.val * p.uBits)).take p.uBits) =
      (lane.tables k y).val := by
  let head := writeBits 2 lane.theta.val ++ [lane.outcome]
  let w := Nat.clog 2 p.Q
  let weights := (List.ofFn fun i => writeBits w (lane.weights i).val).flatMap id
  let row (k : Fin p.r) := List.ofFn fun j => writeBits p.uBits (lane.tables k j).val
  let tables := List.ofFn fun k => (row k).flatMap id
  have hhead : head.length = 3 := by rfl
  have hweight : weights.length = p.b * w := by
    unfold weights
    rw [flatMap_fixed_width _ _ w, List.length_ofFn]
    intro word hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact List.length_ofFn
  have hrowWidths (i : Fin p.r) (word : List Bool) (hw : word ∈ row i) : word.length = p.uBits := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    exact List.length_ofFn
  have hrow (k : Fin p.r) : ((row k).flatMap id).length = p.prime k * p.uBits := by
    rw [flatMap_fixed_width (row k) id _ (hrowWidths k), show (row k).length = p.prime k from List.length_ofFn]
  have hprefix : ((tables.take k.val).flatMap id).length = (p.primes.take k.val).sum * p.uBits := by
    have hmap : tables.map List.length = p.primes.map (fun i => i * p.uBits) := by
      simp only [tables, List.map_ofFn, Function.comp_def, hrow]
      conv_rhs => rw [← List.ofFn_get p.primes, List.map_ofFn]
      rfl
    rw [List.length_flatMap]
    simp only [id_eq]
    rw [List.map_take, hmap, ← List.map_take]
    simpa only [List.map_id, id_eq] using List.sum_map_mul_right (p.primes.take k.val) id p.uBits
  have hk : k.val < tables.length := by simp [tables]
  have he : tables[k.val] = (row k).flatMap id := by
    simp only [tables, List.getElem_ofFn]
  have hs : tables.flatMap id =
      (tables.take k.val).flatMap id ++ (row k).flatMap id ++ (tables.drop (k.val + 1)).flatMap id := by
    rw [flatMap_split_at tables id hk]
    simp only [id_eq, he]
  have hy : y.val < (row k).length := by simp [row]
  have ht : y.val * p.uBits + p.uBits ≤ ((row k).flatMap id).length := by
    rw [hrow, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ y.isLt
  rw [laneWord_parts]
  change natOfBits (((head ++ weights ++ tables.flatMap id).drop
    (3 + p.b * w + (p.primes.take k.val).sum * p.uBits + y.val * p.uBits)).take p.uBits) = _
  rw [List.append_assoc, hs, List.append_assoc ((tables.take k.val).flatMap id),
    ← List.drop_drop (i := y.val * p.uBits),
    ← List.drop_drop (i := (p.primes.take k.val).sum * p.uBits),
    ← List.drop_drop (i := p.b * w), List.drop_left' hhead, List.drop_left' hweight,
    List.drop_left' hprefix, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega),
    flatMap_drop_take (row k) id _ (hrowWidths k) hy]
  simp only [row, id_eq, List.getElem_ofFn]
  exact Sanity.Levelled.natOfBits_writeBits (lane.tables k y).isLt

private theorem lane_eq_fields {p : Grid} {a b : Lane p}
    (ht : a.theta = b.theta) (ho : a.outcome = b.outcome) (hw : a.weights = b.weights)
    (hr : a.tables = b.tables) : a = b := by
  cases a
  cases b
  cases ht
  cases ho
  cases hw
  cases hr
  rfl

theorem decodeLane_word {p : Grid} (lane : Lane p) : decodeLane p lane.word = some lane := by
  have hw : ∀ i ∈ List.range p.b, laneWordWeight p lane.word i < p.Q := by
    intro i hi
    let index : Fin p.b := ⟨i, List.mem_range.mp hi⟩
    exact (laneWordWeight_word lane index).symm ▸ (lane.weights index).isLt
  have hvalid : (List.range p.b).all (fun i => decide (laneWordWeight p lane.word i < p.Q)) = true := by
    rw [List.all_eq_true]
    exact fun i hi => decide_eq_true (hw i hi)
  simp only [decodeLane, hvalid, ite_true, decodeLaneOfWidth, lane_word_length, ne_self_iff_false,
    ite_false, Option.some.injEq]
  apply lane_eq_fields
  · apply Fin.ext
    change natOfBits (lane.word.take 2) % 4 = lane.theta.val
    have h : lane.word.take 2 = writeBits 2 lane.theta.val := by
      simp only [Lane.word, List.append_assoc]
      exact List.take_left' List.length_ofFn
    rw [h, Sanity.Levelled.natOfBits_writeBits lane.theta.isLt, Nat.mod_eq_of_lt lane.theta.isLt]
  · change lane.word[2]?.getD false = lane.outcome
    simp only [Lane.word, List.append_assoc]
    rw [List.getElem?_append_right (show (writeBits 2 lane.theta.val).length ≤ 2 by simp [writeBits]),
      show (writeBits 2 lane.theta.val).length = 2 from List.length_ofFn, Nat.sub_self]
    rfl
  · funext i
    apply Fin.ext
    change laneWordWeight p lane.word i.val % p.Q = (lane.weights i).val
    rw [laneWordWeight_word, Nat.mod_eq_of_lt (lane.weights i).isLt]
  · funext k y
    apply Fin.ext
    change natOfBits ((lane.word.drop _).take p.uBits) % p.U = _
    rw [laneWord_table, Nat.mod_eq_of_lt (lane.tables k y).isLt]

private theorem mapM_some_eq {α β : Type} (f : α → β) (xs : List α) :
    xs.mapM (fun x => some (f x)) = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.mapM_cons, ih]

theorem decodeBundle_bundleWord {p : Grid} (lanes : List (Lane p)) :
    decodeBundle p lanes.length (bundleWord lanes) = some lanes := by
  unfold decodeBundle decodeBundleWith
  rw [ite_eq_left (bundleWord_length lanes), ← List.map_coe_finRange_eq_range, List.mapM_map]
  have h (i : Fin lanes.length) :
      decodeLane p (((bundleWord lanes).drop (i.val * laneWidth p)).take (laneWidth p)) =
        some (lanes.get i) := by
    rw [bundleWord, flatMap_drop_take _ _ _ (fun lane _ => lane_word_length lane) i.isLt]
    exact decodeLane_word _
  simp only [Function.comp_def, h, mapM_some_eq]
  rw [← List.ofFn_eq_map, List.ofFn_get]

end LevelledHE.Lib.GClosed
end
