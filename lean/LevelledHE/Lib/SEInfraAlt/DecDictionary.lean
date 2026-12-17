module

public import LevelledHE.Lib.SEInfraAlt.ReadTiming
public import LevelledHE.Lib.SECircuit.ParamTable
public import LevelledHE.Lib.GInfraAlt.GateDictionary
import LevelledHE.Lib.GClosed.Selection
import LevelledHE.Lib.Efficiency.ParameterInput

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open scoped List
open GInfraAlt (gridRowKey orderedIndices gridDictionaryRows gridDictionaryMasks
  polyTime_gridDictionaryMasks)
open Efficiency (eligibleSublists eligibleSublists_eq_filter boundedEligibleSublists_eq)

/-- The SE dictionary uses the same ordered masks as Part II's gate dictionary, with
the SE arity and degree supplied to `gridDictionaryMasks`. -/
def seDictionaryMasks (lam cap : ℕ) : List ℕ :=
  let p := SE.params lam
  gridDictionaryMasks p.ell p.d cap

theorem seDictionaryMasks_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => seDictionaryMasks p.1 p.2)
      (encProd encUnary encUnary) (encList encNat) := by
  have hd := unary_to_binary.comp (SECircuit.paramD_unary.comp Efficiency.unary_logLam)
  refine (polyTime_gridDictionaryMasks.comp ((readParamsEll_unary.comp (fst _ _)).prod
    ((hd.comp (fst _ _)).prod (snd _ _)))).of_enc_eq fun p => ?_
  simp only [seDictionaryMasks, SE.params, Function.comp_apply]

theorem seDictionaryList_length (π : SE.TransitionParams) :
    (SE.dictionaryList π).length = SE.numMonomials π := by
  exact (Finset.length_sort _).trans (GRead.card_monomialDictionary π.ell π.d)

private theorem orderedIndices_rel {n : ℕ} (s t : List (Fin n)) :
    (s.map Fin.val : List ℕ) ≤ t.map Fin.val ↔ s ≤ t := by
  have h (s t : List (Fin n)) : (s.map Fin.val : List ℕ) < t.map Fin.val ↔ s < t := by
    change List.Lex (· < ·) (s.map Fin.val) (t.map Fin.val) ↔ List.Lex (· < ·) s t
    induction s generalizing t with
    | nil => cases t <;> simp
    | cons x s ih =>
      cases t with
      | nil => simp
      | cons y t => simp only [List.map_cons, List.cons_lex_cons_iff, ih, Fin.val_inj, Fin.lt_def]
  rw [← not_lt, ← not_lt]
  exact not_congr (h t s)

private theorem orderedIndices_sublist {n : ℕ} (I : Finset (Fin n)) :
    orderedIndices I <+ List.range n := by
  unfold orderedIndices
  let _ : Std.Antisymm (α := ℕ) (· ≤ ·) := ⟨fun _ _ => Nat.le_antisymm⟩
  refine List.sublist_of_subperm_of_pairwise
    (((Finset.sort_nodup I (· ≤ ·)).map Fin.val_injective).subperm ?_)
    (List.pairwise_map.mpr (Finset.pairwise_sort I (· ≤ ·)))
    (List.pairwise_lt_range.imp Nat.le_of_lt)
  simp only [List.subset_def, List.mem_map, Finset.mem_sort, List.mem_range]
  rintro _ ⟨i, _, rfl⟩
  exact i.isLt

private theorem indices_eq_of_sublist {n : ℕ} {s : List ℕ} (hs : s <+ List.range n) :
    ∃ I : Finset (Fin n), orderedIndices I = s := by
  let _ : Std.Antisymm (α := ℕ) (· ≤ ·) := ⟨fun _ _ => Nat.le_antisymm⟩
  let I := Finset.univ.filter (fun i : Fin n => i.val ∈ s)
  have hp : (orderedIndices I).Perm s := by
    apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup I (· ≤ ·)).map Fin.val_injective)
      (List.nodup_range.sublist hs)).mpr
    intro i
    simp only [List.mem_map, Finset.mem_sort, I, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, he⟩ => he ▸ hj,
      fun hi => ⟨⟨i, List.mem_range.mp (hs.subset hi)⟩, hi, rfl⟩⟩
  exact ⟨I, List.Perm.eq_of_pairwise' (List.pairwise_map.mpr (Finset.pairwise_sort I (· ≤ ·)))
    (List.Pairwise.sublist hs (List.pairwise_lt_range.imp Nat.le_of_lt)) hp⟩

private theorem seEligibleRows_perm (π : SE.TransitionParams) :
    (eligibleSublists (fun (_ : ℕ) (s : List ℕ) => decide (s.length < π.d)) (List.range π.ell)).Perm
      ((SE.dictionaryList π).map orderedIndices) := by
  rw [eligibleSublists_eq_filter _ (fun s => decide (s.length ≤ π.d)) (by simp)]
  · apply (List.perm_ext_iff_of_nodup
      ((List.nodup_sublists.mpr List.nodup_range).filter _)
      ((Finset.sort_nodup _ _).map ?_)).mpr
    · intro s
      simp only [List.mem_filter, List.mem_sublists, decide_eq_true_eq, List.mem_map,
        Finset.mem_sort,
        GRead.mem_monomialDictionary]
      constructor
      · rintro ⟨hsub, hdeg⟩
        obtain ⟨I, rfl⟩ := indices_eq_of_sublist hsub
        exact ⟨I, by simpa [orderedIndices] using hdeg, rfl⟩
      · rintro ⟨I, hI, rfl⟩
        exact ⟨orderedIndices_sublist I, by simpa [orderedIndices] using hI⟩
    · intro I J h
      have h' := List.map_injective_iff.mpr Fin.val_injective h
      simpa using congrArg List.toFinset h'
  · intro a s
    apply Bool.eq_iff_iff.mpr
    simp only [List.length_cons, decide_eq_true_eq, Bool.and_eq_true]
    omega

set_option linter.style.haveILetI false in
private theorem seDictionaryRows_sorted (π : SE.TransitionParams) :
    ((SE.dictionaryList π).map orderedIndices).Pairwise (fun s t => gridRowKey s ≤ gridRowKey t) := by
  let key (I : Finset (SE.Var π)) : ℕ ×ₗ List (SE.Var π) := toLex (I.card, I.sort)
  letI order : LinearOrder (Finset (SE.Var π)) := LinearOrder.lift' key
    (fun _ _ h => by simpa [key] using congrArg (fun u : ℕ ×ₗ List (SE.Var π) =>
      (ofLex u).2.toFinset) h)
  have h : (SE.dictionaryList π).Pairwise order.le := Finset.pairwise_sort _ _
  refine List.pairwise_map.mpr (h.imp fun {I J} hIJ => ?_)
  change key I ≤ key J at hIJ
  simpa only [gridRowKey, key, Prod.Lex.le_iff, ofLex_toLex, orderedIndices, List.length_map,
    Finset.length_sort, orderedIndices_rel] using hIJ

/-- The cap may be the exact output count. This adapts Part II's
`GInfraAlt.gridDictionaryMasks_eq` to the SE arity and degree. -/
theorem seDictionaryMasks_eq (lam cap : ℕ) (hcap : (SE.params lam).J ≤ cap) :
    seDictionaryMasks lam cap =
      (SE.dictionaryList (SE.params lam).toTransitionParams).map G.monomialMask := by
  let π := (SE.params lam).toTransitionParams
  have hperm := seEligibleRows_perm π
  have hrows : gridDictionaryRows π.ell π.d cap = (SE.dictionaryList π).map orderedIndices := by
    unfold gridDictionaryRows
    rw [boundedEligibleSublists_eq]
    · let rel : List ℕ → List ℕ → Prop := fun s t => gridRowKey s ≤ gridRowKey t
      let _ : Std.Antisymm rel := ⟨fun _ _ hab hba =>
        congrArg (fun x : ℕ ×ₗ List ℕ => (ofLex x).2) (le_antisymm hab hba)⟩
      apply List.Perm.eq_of_pairwise' (r := rel)
      · simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
          (le := fun s t => decide (rel s t))
          (fun a b c => by simp only [decide_eq_true_eq]; exact le_trans)
          (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
          (eligibleSublists (fun (_ : ℕ) (s : List ℕ) => decide (s.length < π.d)) (List.range π.ell))
      · exact seDictionaryRows_sorted π
      · exact (List.mergeSort_perm _ _).trans hperm
    · simpa only [hperm.length_eq, List.length_map, seDictionaryList_length] using hcap
  unfold seDictionaryMasks gridDictionaryMasks G.monomialMask
  change ((gridDictionaryRows π.ell π.d cap).map fun s => (s.map fun i => 2 ^ i).sum) = _
  rw [hrows]
  simp only [orderedIndices, List.map_map, Function.comp_def]
  rfl

theorem seMonomialMask_testBit {π : SE.TransitionParams} (I : Finset (SE.Var π)) (i : SE.Var π) :
    (G.monomialMask I).testBit i.val = indicatorPoint I i := by
  apply Bool.eq_iff_iff.mpr
  simp only [GClosed.testBit_monomialMask, indicatorPoint, decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, he⟩ => (Fin.ext he : j = i) ▸ hj, fun h => ⟨i, h, rfl⟩⟩

end LevelledHE.Lib.SEInfraAlt

end
