module

public import LevelledHE.Lib.Efficiency.DictionaryOrder
public import LevelledHE.Lib.Efficiency.EligibleSublists

/-! Incremental eligibility for bounded enumeration of dictionary rows. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open LevelledHE.Lib.Security
open scoped List

/-- The coordinate of one indicator variable, ignoring its value. -/
def indicatorCoordinate (a : TransitionVariable) : ℕ × ℕ := (a.1, a.2.1)

/-- Prepend a variable only when the cap for its field and coordinate uniqueness are preserved. -/
def dictionaryExtend (cap : ℕ → ℕ) (a : TransitionVariable) (s : List TransitionVariable) : Bool :=
  decide (s.countP (fun b => b.1 == a.1) < cap a.1) &&
    !(s.any fun b => indicatorCoordinate b == indicatorCoordinate a)

/-- A list obeys the per-field cap and uses each coordinate at most once. -/
def DictionaryEligible (cap : ℕ → ℕ) (s : List TransitionVariable) : Prop :=
  (∀ r, s.countP (fun v => v.1 == r) ≤ cap r) ∧ (s.map indicatorCoordinate).Nodup

theorem dictionaryEligible_cons_iff (cap : ℕ → ℕ) (a : TransitionVariable)
    (s : List TransitionVariable) :
    DictionaryEligible cap (a :: s) ↔
      DictionaryEligible cap s ∧ dictionaryExtend cap a s = true := by
  simp only [DictionaryEligible, dictionaryExtend, List.countP_cons, List.map_cons,
    List.nodup_cons, List.mem_map, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.any_eq_false, beq_iff_eq]
  constructor
  · rintro ⟨hc, hn, hs⟩
    refine ⟨⟨fun r => ?_, hs⟩, ?_, ?_⟩
    · have h := hc r
      omega
    · have h := hc a.1
      simp at h
      omega
    · exact fun b hb h => hn ⟨b, hb, h⟩
  · rintro ⟨⟨hc, hs⟩, ha, hn⟩
    refine ⟨?_, ?_, hs⟩
    · intro r
      by_cases hr : a.1 = r
      · subst r
        simp only [ite_true]
        omega
      · simpa only [beq_iff_eq, ite_eq_right hr, Nat.add_zero] using hc r
    · rintro ⟨b, hb, h⟩
      exact hn b hb h

theorem eligibleDictionary_eq_filter (cap : ℕ → ℕ) (vars : List TransitionVariable) :
    eligibleSublists (dictionaryExtend cap) vars =
      vars.sublists.filter (fun s => by classical exact decide (DictionaryEligible cap s)) := by
  classical
  apply eligibleSublists_eq_filter
  · simp [DictionaryEligible]
  · intro a s
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, dictionaryEligible_cons_iff]

theorem mem_eligibleDictionary {cap : ℕ → ℕ} {vars s : List TransitionVariable} :
    s ∈ eligibleSublists (dictionaryExtend cap) vars ↔ s <+ vars ∧ DictionaryEligible cap s := by
  classical
  rw [eligibleDictionary_eq_filter]
  simp only [List.mem_filter, List.mem_sublists, decide_eq_true_eq]

theorem nodup_eligibleDictionary (cap : ℕ → ℕ) {vars : List TransitionVariable}
    (hv : vars.Nodup) : (eligibleSublists (dictionaryExtend cap) vars).Nodup := by
  rw [eligibleDictionary_eq_filter]
  exact hv.sublists.filter _

private theorem varTriplesOf_order (π : TransitionParams) (r : ℕ) :
    (varTriplesOf π r).Pairwise (fun a b => tripleKey a < tripleKey b) := by
  rw [varTriplesOf, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro j _
    apply List.pairwise_map.mpr
    apply (List.pairwise_lt_range' (s := 1) 1).imp
    intro x y h
    exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h⟩)⟩)
  · apply List.pairwise_lt_range.imp
    intro j k hjk a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, Prod.Lex.lt_iff.mpr (Or.inl hjk)⟩)

theorem varTriples_order (π : TransitionParams) :
    (varTriples π).Pairwise (fun a b => tripleKey a < tripleKey b) := by
  rw [varTriples, List.pairwise_flatMap]
  refine ⟨fun r _ => varTriplesOf_order π r, ?_⟩
  apply (Finset.sortedLT_sort π.R).pairwise.imp
  rintro r r' h ⟨r₀, j, a⟩ ha ⟨r₁, k, b⟩ hb
  obtain ⟨rfl, _⟩ := mem_varTriplesOf.mp ha
  obtain ⟨rfl, _⟩ := mem_varTriplesOf.mp hb
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

private theorem pairwise_eq_of_mem_triples {s t : List TransitionVariable}
    (hs : s.Pairwise (fun a b => tripleKey a < tripleKey b))
    (ht : t.Pairwise (fun a b => tripleKey a < tripleKey b))
    (hm : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  apply List.map_injective_iff.mpr tripleKey_injective
  apply (List.pairwise_map.mpr hs).eq_of_mem_iff (List.pairwise_map.mpr ht)
  intro x
  simp only [List.mem_map, hm]

set_option linter.style.haveILetI false in
theorem dictionaryRow_sublist (π : TransitionParams) (I : Finset (Var π)) :
    dictionaryRow I <+ varTriples π := by
  have h (a : TransitionVariable) (ha : a ∈ dictionaryRow I) : a ∈ varTriples π := by
    obtain ⟨v, _, rfl⟩ := mem_dictionaryRow.mp ha
    apply List.mem_toFinset.mp
    simpa only [toFinset_varTriples] using v.property
  letI tripleOrder : LinearOrder TransitionVariable := LinearOrder.lift' tripleKey tripleKey_injective
  letI : LE TransitionVariable := tripleOrder.toLE
  have hn : (dictionaryRow I).Nodup := (pairwise_dictionaryRow I).imp (fun h => by
    rintro rfl
    exact lt_irrefl _ h)
  exact List.sublist_of_subperm_of_pairwise (r := tripleOrder.le) (List.subperm_of_subset hn h)
    ((pairwise_dictionaryRow I).imp fun h => h.le) ((varTriples_order π).imp fun h => h.le)

theorem exists_dictionaryRow_of_sublist {π : TransitionParams} {s : List TransitionVariable}
    (hs : s <+ varTriples π) : ∃ I : Finset (Var π), s = dictionaryRow I := by
  let I := (s.filterMap (toVar π)).toFinset
  refine ⟨I, pairwise_eq_of_mem_triples ((varTriples_order π).sublist hs)
    (pairwise_dictionaryRow I) ?_⟩
  intro a
  rw [mem_dictionaryRow]
  constructor
  · intro h
    have hv : a ∈ π.varSet := by simpa only [← toFinset_varTriples, List.mem_toFinset] using hs.subset h
    exact ⟨⟨a, hv⟩, List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨a, h, by simp only [toVar, dite_eq_left hv]⟩), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hv)
    have hva : a ∈ π.varSet := by
      rw [← toFinset_varTriples]
      exact List.mem_toFinset.mpr (hs.subset ha)
    have hto : toVar π a = some (⟨a, hva⟩ : Var π) := by simp only [toVar, dite_eq_left hva]
    have he' : a = v.val :=
      congrArg (fun v : Var π => v.val) (Option.some.inj (hto.symm.trans he))
    exact he' ▸ ha

set_option linter.style.haveILetI false in
theorem dictionaryEligible_row_iff (π : TransitionParams) (I : Finset (Var π)) :
    DictionaryEligible π.g (dictionaryRow I) ↔ I ∈ dictionary π := by
  letI varOrder : LinearOrder (Var π) := tripleVarOrder π
  letI : LE (Var π) := varOrder.toLE
  have hn := Finset.sort_nodup I varOrder.le
  have hc (r) : (dictionaryRow I).countP (fun v => v.1 == r) =
      (I.filter fun v => v.r = r).card := by
    rw [dictionaryRow, List.countP_map]
    change (I.sort varOrder.le).countP (fun v => v.r == r) = _
    have hcount := (List.Nodup.card_eq_countP (P := fun v : Var π => v.r = r) hn).symm
    rw [Finset.sort_toFinset] at hcount
    rw [← hcount]
    congr 1
  have hco : ((dictionaryRow I).map indicatorCoordinate).Nodup ↔
      (I.image fun v => (v.r, v.j)).card = I.card := by
    rw [dictionaryRow, List.map_map, List.nodup_map_iff_inj_on hn, Finset.card_image_iff]
    simp only [Set.InjOn, Finset.mem_coe, Finset.mem_sort, Function.comp_def,
      indicatorCoordinate, Var.r, Var.j]
  unfold DictionaryEligible dictionary
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hco, hc]
  apply and_congr_left
  intro _
  refine ⟨fun h r _ => h r, fun h r => ?_⟩
  by_cases hr : r ∈ π.R
  · exact h r hr
  · have he : (I.filter fun v => v.r = r) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hvr := (Finset.mem_filter.mp hv).2
      apply hr
      exact hvr ▸ (TransitionParams.mem_varSet.mp v.property).1
    simp [he]

theorem eligibleDictionary_perm_rows (π : TransitionParams) :
    (eligibleSublists (dictionaryExtend π.g) (varTriples π)).Perm (dictionaryRows π) := by
  apply (List.perm_ext_iff_of_nodup (nodup_eligibleDictionary _ (nodup_varTriples π))
    ((nodup_monomialSets π).map (dictionaryRow_injective π))).mpr
  intro s
  rw [mem_eligibleDictionary]
  simp only [List.mem_map, mem_monomialSets]
  constructor
  · intro ⟨hs, hd⟩
    obtain ⟨I, rfl⟩ := exists_dictionaryRow_of_sublist hs
    exact ⟨I, (dictionaryEligible_row_iff π I).mp hd, rfl⟩
  · rintro ⟨I, hI, rfl⟩
    exact ⟨dictionaryRow_sublist π I, (dictionaryEligible_row_iff π I).mpr hI⟩

theorem length_eligibleDictionary (π : TransitionParams) :
    (eligibleSublists (dictionaryExtend π.g) (varTriples π)).length = numMonomials π := by
  rw [(eligibleDictionary_perm_rows π).length_eq]
  exact (List.length_map ..).trans (length_monomialSets π)

end LevelledHE.Lib.Efficiency

end
