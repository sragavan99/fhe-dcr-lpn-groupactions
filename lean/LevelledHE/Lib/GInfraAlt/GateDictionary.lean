module

public import LevelledHE.Lib.GInfraAlt.GateRational
public import LevelledHE.Lib.GRead.Dictionary
public import LevelledHE.Lib.Efficiency.EligibleSublists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import Mathlib.Data.List.Perm.Subperm

/-! # Enumerating the public gate dictionary within its actual cardinality -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead Efficiency Cslib Turing.MultiTapeTM ComputableInPolyTime
open scoped List

private abbrev encRow := encList encUnary

/-- Compare a row by its cardinality and then its increasing indices. -/
def gridRowKey (s : List ℕ) : ℕ ×ₗ List ℕ :=
  toLex (s.length, s)

/-- First differing index, with lengths as the fallback after a common prefix. -/
def gridRowLexLt (s t : List ℕ) : Bool :=
  let first := ((s.zip t).dropWhile fun p => p.1 == p.2).headD (s.length, t.length)
  decide (first.1 < first.2)

private theorem gridRowLexLt_iff (s t : List ℕ) :
    gridRowLexLt s t = true ↔ s < t := by
  change gridRowLexLt s t = true ↔ List.Lex (· < ·) s t
  induction s generalizing t with
  | nil => cases t <;> simp [gridRowLexLt]
  | cons a s ih =>
    cases t with
    | nil => simp [gridRowLexLt]
    | cons b t =>
      by_cases h : a = b
      · subst b
        simp only [gridRowLexLt, List.zip_cons_cons, List.dropWhile_cons, beq_self_eq_true,
          ite_true, List.length_cons, List.cons_lex_cons_iff, lt_self_iff_false, true_and, false_or] at *
        cases h : (s.zip t).dropWhile (fun p => p.1 == p.2) <;> simpa [h] using ih t
      · simp [gridRowLexLt, List.cons_lex_cons_iff, h]

private theorem polyTime_gridRowLexLt :
    ComputableInPolyTime (fun a : List ℕ × List ℕ => gridRowLexLt a.1 a.2)
      (encProd encRow encRow) encBool := by
  let e := encProd encRow encRow
  let pair := encProd encUnary encUnary
  have htest := beq (snd e pair).fst' (snd e pair).snd'
  have hfirst := dropWhileWithInput (pred := fun (_ : List ℕ × List ℕ) (a : ℕ × ℕ) => a.1 == a.2)
    (zip encUnary encUnary) htest
  have hl := (length_list encUnary).comp (fst encRow encRow)
  have hr := (length_list encUnary).comp (snd encRow encRow)
  have h := listHeadDWithInput hfirst (hl.prod hr)
  exact unary_lt' h.fst' h.snd'

private theorem polyTime_rowLe :
    ComputableInPolyTime (fun a : List ℕ × List ℕ => decide (gridRowKey a.1 ≤ gridRowKey a.2))
      (encProd encRow encRow) encBool := by
  have hl := fst encRow encRow
  have hr := snd encRow encRow
  have hlenL := (length_list encUnary).comp hl
  have hlenR := (length_list encUnary).comp hr
  have h := bool_or' (unary_lt' hlenL hlenR)
    (bool_and' (beq hlenL hlenR) (bool_not.comp (polyTime_gridRowLexLt.comp (hr.prod hl))))
  refine h.of_enc_eq fun a => congrArg encBool (Bool.eq_iff_iff.mpr ?_)
  rw [decide_eq_true_eq, Prod.Lex.le_iff]
  simp only [gridRowKey, ofLex_toLex, Function.comp_apply, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true']
  rw [← Bool.not_eq_true, gridRowLexLt_iff, not_lt]

/-- Enumerate all rows of at most `degree` bits and sort by size and indices. -/
def gridDictionaryRows (b degree cap : ℕ) : List (List ℕ) :=
  let rows := boundedEligibleSublists (fun d (_ : ℕ) s => decide (s.length < d))
    degree cap (List.range b)
  rows.mergeSort fun s t => decide (gridRowKey s ≤ gridRowKey t)

/-- Convert the ordered rows to their bit masks. -/
def gridDictionaryMasks (b degree cap : ℕ) : List ℕ :=
  (gridDictionaryRows b degree cap).map fun s => (s.map fun i => 2 ^ i).sum

theorem polyTime_gridDictionaryMasks :
    ComputableInPolyTime (fun a : ℕ × ℕ × ℕ => gridDictionaryMasks a.1 a.2.1 a.2.2)
      (encProd encUnary (encProd encNat encUnary)) (encList encNat) := by
  let et := encList encRow
  let ep := encProd encNat encUnary
  let ei := encProd encUnary ep
  have hb := fst encUnary ep
  have hcap := snd encUnary ep
  have htest : ComputableInPolyTime (fun a : ℕ × ℕ × List ℕ => decide (a.2.2.length < a.1))
      (encProd encNat (encProd encUnary encRow)) encBool :=
    binary_lt' (unary_to_binary.comp ((length_list encUnary).comp (snd encNat
      (encProd encUnary encRow)).snd')) (fst encNat (encProd encUnary encRow))
  have hrows := (polyTime_boundedEligibleSublists encNat encUnary
    (fun d (_ : ℕ) s => decide (s.length < d)) htest).comp (hcap.prod (range.comp hb))
  have hp := polyTime_rowLe.comp
    (((fst (encProd ei encRow) encRow).snd').prod (snd (encProd ei encRow) encRow))
  have hs := mergeSortWithInput (r := fun _ a b => gridRowKey a ≤ gridRowKey b) hrows hp
    (fun _ _ _ _ => le_trans) (fun _ _ _ => le_total _ _)
  have hmask := binary_sum.comp (mapWith (binary_two_pow.comp (snd encBool encUnary))
    (const false) (id' (encIn := encRow)))
  exact (mapWith (hmask.comp (snd encBool encRow)) (const false) hs).of_enc_eq
    (fun a => rfl)

/-- The canonical increasing indices of a dictionary entry. -/
def orderedIndices {b : ℕ} (I : Finset (Fin b)) : List ℕ :=
  I.sort.map Fin.val

private theorem orderedIndices_inj (b : ℕ) : Function.Injective (orderedIndices (b := b)) := by
  intro I J h
  have h' := List.map_injective_iff.mpr Fin.val_injective h
  simpa using congrArg List.toFinset h'

private theorem orderedIndices_nodup {b : ℕ} (I : Finset (Fin b)) :
    (orderedIndices I).Nodup :=
  (Finset.sort_nodup _ _).map Fin.val_injective

private theorem orderedIndices_sorted {b : ℕ} (I : Finset (Fin b)) :
    (orderedIndices I).Pairwise (· ≤ ·) := by
  apply List.pairwise_map.mpr
  change (I.sort).Pairwise (· ≤ ·)
  exact Finset.pairwise_sort _ _

private theorem orderedIndices_mem {b i : ℕ} {I : Finset (Fin b)} :
    i ∈ orderedIndices I ↔ ∃ j ∈ I, (j : ℕ) = i := by
  simp [orderedIndices, List.mem_map]

private theorem orderedIndices_sublist {b : ℕ} (I : Finset (Fin b)) :
    orderedIndices I <+ List.range b := by
  have hs : orderedIndices I ⊆ List.range b := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := orderedIndices_mem.mp hi
    exact List.mem_range.mpr j.isLt
  exact List.sublist_of_subperm_of_pairwise ((orderedIndices_nodup I).subperm hs)
    (orderedIndices_sorted I) (List.pairwise_lt_range.imp Nat.le_of_lt)

private theorem row_of_sublist {b : ℕ} {s : List ℕ} (hs : s <+ List.range b) :
    ∃ I : Finset (Fin b), orderedIndices I = s := by
  let I := (Finset.univ : Finset (Fin b)).filter (fun i => i.val ∈ s)
  have hmem (a : ℕ) : a ∈ orderedIndices I ↔ a ∈ s := by
    constructor
    · rintro h
      obtain ⟨j, hj, rfl⟩ := orderedIndices_mem.mp h
      exact (Finset.mem_filter.mp hj).2
    · intro h
      have hb := List.mem_range.mp (hs.subset h)
      exact orderedIndices_mem.mpr ⟨⟨a, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  have hp := (List.perm_ext_iff_of_nodup (orderedIndices_nodup I)
    (List.nodup_range.sublist hs)).mpr hmem
  exact ⟨I, List.Perm.eq_of_pairwise' (orderedIndices_sorted I)
    (List.Pairwise.sublist hs (List.pairwise_lt_range.imp Nat.le_of_lt)) hp⟩

private theorem lex_map_natVal {b : ℕ} (s t : List (Fin b)) :
    List.Lex (· < ·) (s.map Fin.val) (t.map Fin.val) ↔ List.Lex (· < ·) s t := by
  induction s generalizing t with
  | nil => cases t <;> simp
  | cons x s ih =>
    cases t with
    | nil => simp
    | cons y t => simp only [List.map_cons, List.cons_lex_cons_iff, ih, Fin.val_inj, Fin.lt_def]

set_option linter.style.haveILetI false in
private theorem dictionaryRows_sorted (p : Grid) :
    (p.dictionaryList.map orderedIndices).Pairwise (fun s t => gridRowKey s ≤ gridRowKey t) := by
  let setKey (I : Finset (Fin p.b)) : ℕ ×ₗ List (Fin p.b) := toLex (I.card, I.sort)
  have hinj : Function.Injective setKey := by
    intro I K h
    simpa [setKey] using congrArg (fun u : ℕ ×ₗ List (Fin p.b) => (ofLex u).2.toFinset) h
  letI order : LinearOrder (Finset (Fin p.b)) := LinearOrder.lift' setKey hinj
  have h : p.dictionaryList.Pairwise order.le := by
    change (p.dictionary.sort order.le).Pairwise order.le
    exact Finset.pairwise_sort _ _
  apply List.pairwise_map.mpr
  apply h.imp
  intro I J hIJ
  change setKey I ≤ setKey J at hIJ
  have hcomp : orderedIndices I ≤ orderedIndices J ↔ (I.sort : List (Fin p.b)) ≤ J.sort := by
    rw [← not_lt, ← not_lt]
    exact not_congr (lex_map_natVal _ _)
  simpa only [gridRowKey, setKey, Prod.Lex.le_iff, ofLex_toLex, List.length_map, Finset.length_sort,
    hcomp, show ∀ s : Finset (Fin p.b), (orderedIndices s).length = s.card from
      fun s => by simp only [orderedIndices, List.length_map, Finset.length_sort]] using hIJ

private theorem eligibleRows_perm (p : Grid) :
    (eligibleSublists (fun (_ : ℕ) (s : List ℕ) => decide (s.length < p.g)) (List.range p.b)).Perm
      (p.dictionaryList.map orderedIndices) := by
  rw [eligibleSublists_eq_filter _ (fun s => decide (s.length ≤ p.g)) (by simp)]
  · have hl := (List.nodup_sublists.mpr (List.nodup_range (n := p.b))).filter (fun s : List ℕ =>
      decide (s.length ≤ p.g))
    have hr : (p.dictionaryList.map orderedIndices).Nodup :=
      (Finset.sort_nodup _ _).map (orderedIndices_inj _)
    refine (List.perm_ext_iff_of_nodup hl hr).mpr ?_
    intro s
    simp only [List.mem_filter, List.mem_sublists, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨hsub, hdeg⟩
      obtain ⟨I, rfl⟩ := row_of_sublist hsub
      refine ⟨I, ?_, rfl⟩
      have hd : I.card ≤ p.g := by
        simpa only [orderedIndices, List.length_map, Finset.length_sort] using hdeg
      simpa only [Grid.dictionaryList, P2.monomialDictionaryList, Finset.mem_sort] using
        (mem_monomialDictionary.mpr hd : I ∈ P2.monomialDictionary p.b p.g)
    · rintro ⟨I, hI, rfl⟩
      have hI' : I ∈ P2.monomialDictionary p.b p.g := by
        simpa only [Grid.dictionaryList, P2.monomialDictionaryList, Finset.mem_sort] using hI
      have hd := mem_monomialDictionary.mp hI' 
      exact ⟨orderedIndices_sublist I, by simpa only [orderedIndices, List.length_map,
        Finset.length_sort] using hd⟩
  · intro a s
    apply Bool.eq_iff_iff.mpr
    simp only [List.length_cons, decide_eq_true_eq, Bool.and_eq_true]
    omega

theorem gridDictionaryRows_eq (p : Grid) (cap : ℕ) (hcap : p.J ≤ cap) :
    gridDictionaryRows p.b p.g cap = p.dictionaryList.map orderedIndices := by
  unfold gridDictionaryRows
  rw [boundedEligibleSublists_eq]
  · let rel : List ℕ → List ℕ → Prop := fun s t => gridRowKey s ≤ gridRowKey t
    let _ : Std.Antisymm rel := ⟨fun a b hab hba =>
      congrArg (fun x : ℕ ×ₗ List ℕ => (ofLex x).2) (le_antisymm hab hba)⟩
    have htrans : ∀ a b c : List ℕ, decide (rel a b) = true → decide (rel b c) = true →
        decide (rel a c) = true := by
      intro a b c
      simp only [decide_eq_true_eq]
      exact le_trans
    have htotal : ∀ a b : List ℕ, decide (rel a b) = true ∨ decide (rel b a) = true := by
      intro a b
      simp only [decide_eq_true_eq]
      exact le_total _ _
    apply List.Perm.eq_of_pairwise' (r := rel)
    · simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
        (le := fun s t => decide (rel s t)) htrans (fun a b => by simpa only [Bool.or_eq_true] using htotal a b)
        (eligibleSublists (fun (_ : ℕ) (s : List ℕ) => decide (s.length < p.g)) (List.range p.b))
    · exact dictionaryRows_sorted p
    · exact (List.mergeSort_perm _ _).trans (eligibleRows_perm p)
  · exact ((eligibleRows_perm p).length_eq.trans (by simp only [List.length_map,
      dictionaryList_length])).le.trans hcap

/-- The machine emits the masks in exactly the dictionary's size-then-lexicographic order. -/
theorem gridDictionaryMasks_eq (p : Grid) (cap : ℕ) (hcap : p.J ≤ cap) :
    gridDictionaryMasks p.b p.g cap = p.dictionaryList.map monomialMask := by
  unfold gridDictionaryMasks monomialMask
  rw [gridDictionaryRows_eq p cap hcap]
  simp only [orderedIndices, List.map_map, Function.comp_def]

end LevelledHE.Lib.GInfraAlt
end
