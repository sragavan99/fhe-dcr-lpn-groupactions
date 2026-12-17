module

public import LevelledHE.Lib.SELevelled.KeyData
import LevelledHE.Sanity.Levelled

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib
open LevelledHE.SE

private theorem drop_fixedBlocks {α β : Type} (write : α → List β) (w : ℕ)
    (hlen : ∀ x, (write x).length = w) (xs : List α) (tail : List β)
    (k : ℕ) (hk : k ≤ xs.length) :
    (xs.flatMap write ++ tail).drop (w * k) = (xs.drop k).flatMap write ++ tail := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons x xs =>
      simp only [List.flatMap_cons, List.append_assoc, Nat.mul_succ, List.drop_succ_cons]
      rw [Nat.add_comm, ← List.drop_drop, List.drop_left' (hlen x)]
      exact ih xs (by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hk)

private theorem drop_fixedRows (t J : ℕ) (rows : List (List SE.Pair)) (tail : List Bool)
    (hrows : ∀ R ∈ rows, R.length = J) (k : ℕ) (hk : k ≤ rows.length) :
    ((rows.flatten.flatMap (SE.pairWord t)) ++ tail).drop ((8 * t * J) * k) =
      (rows.drop k).flatten.flatMap (SE.pairWord t) ++ tail := by
  induction k generalizing rows with
  | zero => simp
  | succ k ih =>
    cases rows with
    | nil => simp at hk
    | cons R rows =>
      simp only [List.flatten_cons, List.flatMap_append, List.append_assoc, Nat.mul_succ,
        List.drop_succ_cons]
      rw [Nat.add_comm, ← List.drop_drop, List.drop_left' (by
        rw [SEClosed.length_flatMap_pairWord, hrows R List.mem_cons_self])]
      exact ih rows (fun R hR => hrows R (List.mem_cons_of_mem _ hR))
        (by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hk)

private theorem length_fixedWords {α β : Type} (write : α → List β) (w : ℕ)
    (hlen : ∀ x, (write x).length = w) (xs : List α) : (xs.flatMap write).length = w * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, hlen, ih, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

private theorem length_flatten_rows (J : ℕ) (rows : List (List SE.Pair))
    (hrows : ∀ R ∈ rows, R.length = J) :
    rows.flatten.length = rows.length * J := by
  induction rows with
  | nil => simp
  | cons R rows ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [hrows R List.mem_cons_self, ih (fun R hR => hrows R (List.mem_cons_of_mem _ hR)), Nat.add_comm]

private theorem unaryHeader (L : ℕ) (fields : List Bool) :
    ((List.replicate L true ++ false :: fields).takeWhile id).length = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [List.replicate_succ, List.cons_append, List.takeWhile_cons, id_eq, ite_true,
      List.length_cons, ih]

/-- The evaluation-key parser recovers exactly the valid key fields, with the fixed-residue
and pair-block codecs of Part I and SEClosed. -/
theorem readEvalKey_evalKeyWord {p : SE.SchemeParams} {key : SE.EvalKey}
    (hN : SE.IsKeyModulus p.toTransitionParams key.N) (hg : key.g < key.N ^ 2)
    (hpowers : key.powers.length = p.M key.L) (hp : ∀ z ∈ key.powers, z < key.N ^ 2)
    (hrows : key.transitions.length = p.M key.L - 1)
    (hr : ∀ R ∈ key.transitions, R.length = p.J ∧ ∀ c ∈ R, SE.PairInRange key.N c) :
    SE.readEvalKey p (SE.evalKeyWord p.t key) = some key := by
  let w := 4 * p.t
  let powers := key.powers.flatMap (writeBits w)
  let rows := key.transitions.flatten.flatMap (SE.pairWord p.t)
  let fields := writeBits w key.N ++ writeBits w key.g ++ powers ++ rows
  have hNword : (writeBits w key.N).length = w := Sanity.Levelled.length_writeBits _ _
  have hgword : (writeBits w key.g).length = w := Sanity.Levelled.length_writeBits _ _
  have hpwords : powers.length = w * p.M key.L := (length_fixedWords (writeBits w) w
    (Sanity.Levelled.length_writeBits w) key.powers).trans (congrArg (w * ·) hpowers)
  have hlen : (SE.evalKeyWord p.t key).length = SE.evalKeyWidth p key.L := by
    simp only [SE.evalKeyWord, SE.evalKeyWidth, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, Sanity.Levelled.length_writeBits, SEClosed.length_flatMap_pairWord,
      length_flatten_rows p.J key.transitions (fun R hR => (hr R hR).1), hrows]
    rw [show (key.powers.flatMap (writeBits (4 * p.t))).length = w * p.M key.L from hpwords]
    dsimp only [w]
    ring
  have hword : SE.evalKeyWord p.t key = true :: (List.replicate key.L true ++ false :: fields) := by
    simp only [SE.evalKeyWord, fields, powers, rows, w, List.append_assoc, List.cons_append, List.nil_append]
  have htail : (SE.evalKeyWord p.t key).drop (key.L + 1) = false :: fields := by
    rw [hword, Nat.add_comm, ← List.drop_drop]
    simp only [List.drop_succ_cons, List.drop_zero, List.drop_left' (List.length_replicate ..)]
  have hfields (k : ℕ) : fields.drop (w * (k + 2)) = (powers ++ rows).drop (w * k) := by
    dsimp only [fields]
    rw [show w * (k + 2) = w + (w + w * k) by ring, ← List.drop_drop, ← List.drop_drop]
    simp only [List.append_assoc, List.drop_left' hNword, List.drop_left' hgword]
  have hpower : ((List.range (p.M key.L)).map fun k =>
      natOfBits ((fields.drop (w * (k + 2))).take w) % key.N ^ 2) = key.powers := by
    apply List.ext_getElem (by simp only [List.length_map, List.length_range, hpowers])
    intro k hleft hk
    have hk' : k < p.M key.L := hpowers ▸ hk
    let z := key.powers[k]
    rw [List.getElem_map, List.getElem_range, hfields,
      drop_fixedBlocks (writeBits w) w (Sanity.Levelled.length_writeBits w) _ _ _ hk.le,
      List.drop_eq_getElem_cons hk, List.flatMap_cons, List.append_assoc,
      List.take_left' (Sanity.Levelled.length_writeBits w z),
      Sanity.Levelled.natOfBits_writeBits (show z < 2 ^ w from
        (hp z (List.getElem_mem hk)).trans (SEClosed.pair_field_bound hN)),
      Nat.mod_eq_of_lt (hp z (List.getElem_mem hk))]
  have htables : ((List.range (p.M key.L - 1)).map fun k =>
      (SE.readPairArray p.t p.J ((fields.drop (w * (p.M key.L + 2))).drop
         (k * (8 * p.t * p.J)))).map (SE.canonicalPair key.N)) = key.transitions := by
    apply List.ext_getElem (by simp only [List.length_map, List.length_range, hrows])
    intro k hleft hk
    let R := key.transitions[k]
    have hR := hr R (List.getElem_mem hk)
    have hchunk : ((fields.drop (w * (p.M key.L + 2))).drop (k * (8 * p.t * p.J))) =
        R.flatMap (SE.pairWord p.t) ++ (key.transitions.drop (k + 1)).flatten.flatMap (SE.pairWord p.t) := by
      rw [hfields, List.drop_left' hpwords, Nat.mul_comm,
        show rows = key.transitions.flatten.flatMap (SE.pairWord p.t) ++ [] by simp only [rows, List.append_nil],
        drop_fixedRows p.t p.J key.transitions [] (fun R hR => (hr R hR).1) k hk.le,
        List.drop_eq_getElem_cons hk, List.flatten_cons, List.flatMap_append, List.append_nil]
    rw [List.getElem_map, List.getElem_range, hchunk, ← hR.1,
      SEClosed.readPairArray_flatMap (t := p.t) _ (fun c hc => ⟨((hR.2 c hc).1).trans (SEClosed.pair_field_bound hN),
        ((hR.2 c hc).2).trans (SEClosed.pair_field_bound hN)⟩)]
    change R.map (SE.canonicalPair key.N) = R
    conv_rhs => rw [← List.map_id R]
    apply List.map_congr_left
    intro c hc
    exact
      Prod.ext (Nat.mod_eq_of_lt (hR.2 c hc).1) (Nat.mod_eq_of_lt (hR.2 c hc).2)
  have hn : natOfBits (fields.take w) = key.N := by
    simp only [fields, List.append_assoc, List.take_left' hNword,
      Sanity.Levelled.natOfBits_writeBits (show key.N < 2 ^ w from SEClosed.modulus_field_bound hN)]
  have hg' : natOfBits ((fields.drop w).take w) % key.N ^ 2 = key.g := by
    simp only [fields, List.append_assoc, List.drop_left' hNword, List.take_left' hgword,
      Sanity.Levelled.natOfBits_writeBits (show key.g < 2 ^ w from hg.trans (SEClosed.pair_field_bound hN)), Nat.mod_eq_of_lt hg]
  have hhead : (SE.evalKeyWord p.t key).headD false = true := hword ▸ rfl
  have hL : ((SE.evalKeyWord p.t key).drop 1 |>.takeWhile id).length = key.L := by
    rw [hword]
    exact unaryHeader key.L fields
  simp only [SE.readEvalKey, hhead, Bool.not_true, Bool.false_eq_true, ite_false, hL, htail,
    List.head?_cons, bne_self_eq_false, Bool.false_or, List.length_take, hlen, min_eq_right (Nat.le_succ _),
    List.drop_succ_cons, List.drop_zero]
  change (if ¬ SE.IsKeyModulus p.toTransitionParams (natOfBits (fields.take w)) then none
    else some _) = some key
  rw [hn, ite_eq_right (not_not_intro hN), hg', hpower, htables]

end LevelledHE.Lib.SELevelled

end
