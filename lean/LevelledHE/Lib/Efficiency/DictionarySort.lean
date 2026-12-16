module

public import LevelledHE.Lib.Efficiency.DictionaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime

/-! Compare encoded rows and sort them by the frozen order. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Turing.MultiTapeTM LevelledHE.Lib.Security
open ComputableInPolyTime

private def tripleLt (a b : TransitionVariable) : Bool :=
  decide (a.1 < b.1) ||
    ((a.1 == b.1) && (decide (a.2.1 < b.2.1) ||
      ((a.2.1 == b.2.1) && decide (a.2.2 < b.2.2))))

private theorem tripleLt_eq (a b : TransitionVariable) :
    tripleLt a b = true ↔ tripleKey a < tripleKey b := by
  simp only [tripleLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Prod.Lex.lt_iff, tripleKey, ofLex_toLex]

private theorem polyTime_tripleLt :
    ComputableInPolyTime (fun p : TransitionVariable × TransitionVariable => tripleLt p.1 p.2)
      (encProd encTransitionVariable encTransitionVariable) encBool := by
  unfold tripleLt
  polytime [encTransitionVariable]

private abbrev encTriplePair := encProd encTransitionVariable encTransitionVariable
private abbrev encRow := encList encTransitionVariable
private abbrev encRowPair := encProd encRow encRow

private def lexRowLt (s t : List TransitionVariable) : Bool :=
  let d := ((s.zip t).dropWhile fun p => p.1 == p.2).headD
    ((s.length, 0, 0), (t.length, 0, 0))
  tripleLt d.1 d.2

private theorem lexRowLt_eq (s t : List TransitionVariable) :
    lexRowLt s t = true ↔ s.map tripleKey < t.map tripleKey := by
  change lexRowLt s t = true ↔ List.Lex (· < ·) (s.map tripleKey) (t.map tripleKey)
  induction s generalizing t with
  | nil =>
    cases t <;> simp [lexRowLt, tripleLt]
  | cons a s ih =>
    cases t with
    | nil => simp [lexRowLt, tripleLt]
    | cons b t =>
      by_cases he : a = b
      · subst b
        simp only [lexRowLt, List.zip_cons_cons, List.dropWhile_cons, beq_self_eq_true,
          ite_true, List.length_cons, List.map_cons, List.cons_lex_cons_iff, lt_self_iff_false,
          true_and, false_or] at *
        cases h : (s.zip t).dropWhile (fun p => p.1 == p.2) <;>
          simpa [h, tripleLt] using ih t
      · have hne : tripleKey a ≠ tripleKey b := fun h => he (tripleKey_injective h)
        simp [lexRowLt, he, hne, tripleLt_eq, List.cons_lex_cons_iff]

private theorem polyTime_lexRowLt :
    ComputableInPolyTime (fun p : List TransitionVariable × List TransitionVariable =>
      lexRowLt p.1 p.2) encRowPair encBool := by
  have hz := zip encTransitionVariable encTransitionVariable
  have htest : ComputableInPolyTime (fun p : (List TransitionVariable × List TransitionVariable) ×
      (TransitionVariable × TransitionVariable) => p.2.1 == p.2.2)
      (encProd encRowPair encTriplePair) encBool := by
    polytime [encRowPair, encTriplePair]
  have htail := dropWhileWithInput (pred := fun _ p => p.1 == p.2) hz htest
  have hlen1 := length_list_binary' (fst encRow encRow)
  have hlen2 := length_list_binary' (snd encRow encRow)
  have hdef := (hlen1.prod ((const (encOut := encNat) 0).prod (const (encOut := encNat) 0))).prod
    (hlen2.prod ((const (encOut := encNat) 0).prod (const (encOut := encNat) 0)))
  exact polyTime_tripleLt.comp (listHeadDWithInput htail hdef)

private def rowLe (s t : List TransitionVariable) : Bool :=
  decide (s.length < t.length) || ((s.length == t.length) && !(lexRowLt t s))

private theorem rowLe_iff (s t : List TransitionVariable) :
    rowLe s t = true ↔ rowKey s ≤ rowKey t := by
  rw [Prod.Lex.le_iff]
  simp only [rowLe, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq, ofLex_toLex, rowKey]
  rw [← Bool.not_eq_true, lexRowLt_eq, not_lt]

private theorem polyTime_rowLe :
    ComputableInPolyTime (fun p : List TransitionVariable × List TransitionVariable =>
      rowLe p.1 p.2) encRowPair encBool := by
  let h1 := length_list_binary' (fst encRow encRow)
  let h2 := length_list_binary' (snd encRow encRow)
  have hswap := (snd encRow encRow).prod (fst encRow encRow)
  exact bool_or' (binary_lt' h1 h2)
    (bool_and' (beq h1 h2) (bool_not.comp (polyTime_lexRowLt.comp hswap)))

private theorem polyTime_orderedInsert :
    ComputableInPolyTime (fun p : List (List TransitionVariable) × List TransitionVariable =>
      p.1.orderedInsert (fun a b => rowKey a ≤ rowKey b) p.2)
      (encProd (encList encRow) encRow) (encList encRow) := by
  let ei := encProd (encList encRow) encRow
  have hp : ComputableInPolyTime (fun p : (List (List TransitionVariable) × List TransitionVariable)
      × List TransitionVariable => !(rowLe p.1.2 p.2)) (encProd ei encRow) encBool :=
    bool_not.comp (polyTime_rowLe.comp ((snd (encList encRow) encRow).comp (fst ei encRow) |>.prod
      (snd ei encRow)))
  have hlist := fst (encList encRow) encRow
  have hval := snd (encList encRow) encRow
  have hfront := takeWhileWithInput (pred := fun p b => !(rowLe p.2 b)) hlist hp
  have hback := dropWhileWithInput (pred := fun p b => !(rowLe p.2 b)) hlist hp
  refine (listAppend' hfront (cons' hval hback)).of_enc_eq ?_
  intro x
  have htest (a b : List TransitionVariable) : (!(rowLe a b)) = decide (¬ rowKey a ≤ rowKey b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_true_eq, ← Bool.not_eq_true, rowLe_iff]
  simp only [htest, List.orderedInsert_eq_take_drop]

/-- Sort rows by cardinality, then by lexicographic order of their triples. -/
def sortDictionaryRows (rows : List (List TransitionVariable)) : List (List TransitionVariable) :=
  rows.insertionSort fun a b => rowKey a ≤ rowKey b

theorem polyTime_sortDictionaryRows :
    ComputableInPolyTime sortDictionaryRows (encList (encList encTransitionVariable))
      (encList (encList encTransitionVariable)) := by
  let step (ss : List (List TransitionVariable)) (s : List TransitionVariable) :=
    ss.orderedInsert (fun a b => rowKey a ≤ rowKey b) s
  have h := foldlWith_of_bounded_growth (par := fun _ : List (List TransitionVariable) => ())
    (list := List.reverse) (init := fun _ => []) (step := fun _ ss s => step ss s)
    (const (encOut := encUnit) ()) (listReverse encRow) (const [])
    (polyTime_orderedInsert.comp (by polytime : ComputableInPolyTime
      (fun p : (Unit × List (List TransitionVariable)) × List TransitionVariable => (p.1.2, p.2))
      (encProd (encProd encUnit (encList encRow)) encRow) (encProd (encList encRow) encRow)))
    (growth := fun x => 2 * (encList encRow x).length + 1)
    (((PolyBounded.const 2).mul (ComputableInPolyTime.id'
      (encIn := encList encRow)).polyBounded_length).add (.const 1))
    (fun x ss s hs => ?_)
  · have heq (xs : List (List TransitionVariable)) :
        sortDictionaryRows xs = xs.foldr (fun s ss => step ss s) [] := by
      induction xs with
      | nil => simp [sortDictionaryRows]
      | cons a xs ih =>
        simp only [sortDictionaryRows, List.insertionSort_cons, List.foldr_cons]
        exact congrArg (fun s => step s a) ih
    refine h.of_enc_eq fun x => ?_
    simp only [heq, List.foldr_eq_foldl_reverse]
  · have hx : s ∈ x := by simpa only [List.mem_reverse] using hs
    have hsize := SizedListEncoding.length_elem_le (encA := encRow) (encL := encList encRow) x s hx
    have hp := (List.perm_orderedInsert (fun a b => rowKey a ≤ rowKey b) s ss)
    have hlen := (hp.flatMap_right (Cslib.Encoding.delimit ∘ encRow)).length_eq
    change (encList encRow (step ss s)).length = (encList encRow (s :: ss)).length at hlen
    simp only [encList_cons, List.length_append, length_delimit] at hlen
    omega

set_option linter.style.haveILetI false in
theorem sortDictionaryRows_eq_of_perm (π : TransitionParams) {rows : List (List TransitionVariable)}
    (h : rows.Perm (dictionaryRows π)) : sortDictionaryRows rows = dictionaryRows π := by
  have hinj : Function.Injective rowKey := by
    intro a b h
    apply List.map_injective_iff.mpr tripleKey_injective
    exact congrArg (fun p : ℕ ×ₗ List TripleOrder => (ofLex p).2) h
  let r : List TransitionVariable → List TransitionVariable → Prop := fun a b => rowKey a ≤ rowKey b
  letI : Std.Antisymm r := ⟨fun a b hab hba => hinj (le_antisymm hab hba)⟩
  letI : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  letI : Std.Total r := ⟨fun a b => le_total (rowKey a) (rowKey b)⟩
  exact List.Perm.eq_of_pairwise' (r := r) (List.pairwise_insertionSort r rows)
    (pairwise_dictionaryRows π) ((List.perm_insertionSort r rows).trans h)

end LevelledHE.Lib.Efficiency

end
