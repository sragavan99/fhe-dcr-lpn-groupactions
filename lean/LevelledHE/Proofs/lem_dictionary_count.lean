module

public import LevelledHE.Statements.lem_dictionary_count
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace LevelledHE

open Finset

private noncomputable def labelGraph {A B : Type} (s : Finset A) (f : s → B) :
    Finset (A × B) := by
  classical
  exact s.attach.image fun x => (x.1, f x)

private theorem mem_labelGraph {A B : Type} {s : Finset A} {f : s → B} {x : A × B} :
    x ∈ labelGraph s f ↔ ∃ h : x.1 ∈ s, f ⟨x.1, h⟩ = x.2 := by
  classical
  rcases x with ⟨a, b⟩
  simp only [labelGraph, mem_image, mem_attach, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a', ha'⟩, ha, hb⟩
    change a' = a at ha
    subst a'
    exact ⟨ha', hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨⟨a, ha⟩, rfl, hb⟩

private theorem labelGraph_card {A B : Type} (s : Finset A) (f : s → B) :
    (labelGraph s f).card = s.card := by
  classical
  rw [labelGraph, card_image_of_injective, card_attach]
  intro x y h
  exact Subtype.ext (congrArg Prod.fst h)

private theorem labelGraph_injOn {A B : Type} (s : Finset A) (f : s → B) :
    Set.InjOn Prod.fst (labelGraph s f : Set (A × B)) := by
  rintro ⟨a, x⟩ hx ⟨b, y⟩ hy (rfl : a = b)
  obtain ⟨ha, hx⟩ := mem_labelGraph.mp hx
  obtain ⟨_, hy⟩ := mem_labelGraph.mp hy
  exact Prod.ext rfl (hx.symm.trans hy)

private theorem labelGraph_image_fst {A B : Type} [DecidableEq A] (s : Finset A) (f : s → B) :
    (labelGraph s f).image Prod.fst = s := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hx
    exact (mem_labelGraph.mp hab).choose
  · intro hx
    exact mem_image.mpr ⟨(x, f ⟨x, hx⟩), mem_labelGraph.mpr ⟨hx, rfl⟩, rfl⟩

private theorem exists_labelGraph {A B : Type} [DecidableEq A] (I : Finset (A × B))
    (hI : Set.InjOn Prod.fst (I : Set (A × B))) :
    ∃ f : ↥(I.image Prod.fst) → B, labelGraph (I.image Prod.fst) f = I := by
  classical
  have h (a : ↥(I.image Prod.fst)) : ∃ b : B, (a.1, b) ∈ I := by
    obtain ⟨⟨x, b⟩, hx, hax⟩ := mem_image.mp a.2
    exact ⟨b, hax ▸ hx⟩
  choose f hf using h
  refine ⟨f, ?_⟩
  ext z
  rcases z with ⟨a, b⟩
  constructor
  · intro hz
    obtain ⟨ha, hfb⟩ := mem_labelGraph.mp hz
    simpa only [hfb] using hf ⟨a, ha⟩
  · intro hz
    have ha : a ∈ I.image Prod.fst := mem_image_of_mem Prod.fst hz
    exact mem_labelGraph.mpr ⟨ha, congrArg Prod.snd (hI (hf ⟨a, ha⟩) hz rfl)⟩

private noncomputable def fieldSets (A B : Type) [Fintype A] [Fintype B] (g : ℕ) :
    Finset (Finset (A × B)) := by
  classical
  exact univ.filter fun I => I.card ≤ g ∧ Set.InjOn Prod.fst (I : Set (A × B))

private theorem mem_fieldSets {A B : Type} [Fintype A] [Fintype B] {g : ℕ} {I : Finset (A × B)} :
    I ∈ fieldSets A B g ↔ I.card ≤ g ∧ Set.InjOn Prod.fst (I : Set (A × B)) := by
  classical
  simp [fieldSets]

private theorem fieldSets_card_at {A B : Type} [Fintype A] [Fintype B] {g k : ℕ} (hk : k ≤ g) :
    ((fieldSets A B g).filter fun I => I.card = k).card =
      (Fintype.card A).choose k * (Fintype.card B) ^ k := by
  classical
  let supports := (univ : Finset A).powersetCard k
  let assignments := Σ s : supports, (s.1 : Finset A) → B
  let e : assignments → Finset (A × B) := fun x => labelGraph x.1.1 x.2
  have hcard (s : supports) : s.1.card = k := (mem_powersetCard.mp s.2).2
  have he : (univ : Finset assignments).card =
      ((fieldSets A B g).filter fun I => I.card = k).card := by
    refine card_nbij e ?_ ?_ ?_
    · intro x _
      exact mem_filter.mpr ⟨mem_fieldSets.mpr
        ⟨(labelGraph_card _ _).trans_le ((hcard x.1).trans_le hk), labelGraph_injOn _ _⟩,
        (labelGraph_card _ _).trans (hcard x.1)⟩
    · rintro ⟨s, f⟩ _ ⟨t, f'⟩ _ h
      change labelGraph s.1 f = labelGraph t.1 f' at h
      have hst : s = t := Subtype.ext (by
        simpa only [labelGraph_image_fst] using congrArg (image Prod.fst) h)
      subst t
      have hff : f = f' := by
        funext x
        have hm : (x.1, f x) ∈ labelGraph s.1 f := mem_labelGraph.mpr ⟨x.2, rfl⟩
        rw [h] at hm
        exact (mem_labelGraph.mp hm).choose_spec.symm
      subst f'
      rfl
    · intro I hI
      have hkI := (mem_filter.mp hI).2
      have hinj := (mem_fieldSets.mp (mem_filter.mp hI).1).2
      have hIcard := (card_image_of_injOn hinj).trans hkI
      let s : supports := ⟨I.image Prod.fst, mem_powersetCard.mpr ⟨subset_univ _, hIcard⟩⟩
      obtain ⟨f, hf⟩ := exists_labelGraph I hinj
      exact ⟨⟨s, f⟩, mem_univ _, hf⟩
  rw [← he, card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe, hcard, sum_const, nsmul_eq_mul,
    card_univ]
  rw [show supports.card = _ from card_powersetCard k (univ : Finset A), card_univ, Nat.cast_id]

private theorem fieldSets_card (A B : Type) [Fintype A] [Fintype B] (g : ℕ) :
    (fieldSets A B g).card =
      ∑ k ∈ range (g + 1), (Fintype.card A).choose k * (Fintype.card B) ^ k := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun I : Finset (A × B) => I.card)
    (t := range (g + 1)) (fun I hI => mem_range.mpr (Nat.lt_succ_of_le (mem_fieldSets.mp hI).1))]
  exact sum_congr rfl fun k hk => fieldSets_card_at (Nat.le_of_lt_succ (mem_range.mp hk))

/-- Choosing distinct coordinates with labels is a restriction on choosing arbitrary indicators. -/
theorem Lib.Params.dictionary_field_count_le (d symbols g : ℕ) :
    (∑ j ∈ range (g + 1), d.choose j * symbols ^ j) ≤
      ∑ j ∈ range (g + 1), (d * symbols).choose j := by
  classical
  apply sum_le_sum
  intro j hj
  have h := fieldSets_card_at (A := Fin d) (B := Fin symbols) (Nat.le_of_lt_succ (mem_range.mp hj))
  simp only [Fintype.card_fin] at h
  rw [← h, ← show ((univ : Finset (Fin d × Fin symbols)).powersetCard j).card =
      (d * symbols).choose j by rw [card_powersetCard, card_univ, Fintype.card_prod]; simp]
  apply card_le_card
  intro I hI
  exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hI).2⟩

private abbrev FieldPair (π : TransitionParams) (r : π.R) :=
  Fin (π.d r) × Fin ((r : ℕ) - 1)

private def fieldEmbed {π : TransitionParams} (r : π.R) : FieldPair π r ↪ Var π where
  toFun x := ⟨(r, x.1, x.2 + 1), TransitionParams.mem_varSet.mpr
    ⟨r.2, x.1.2, Nat.succ_pos _, by
      change (x.2 : ℕ) + 1 < (r : ℕ)
      have h := x.2.2
      omega⟩⟩
  inj' := by
    intro x y h
    have hxy := congrArg Subtype.val h
    simp only [Prod.mk.injEq, true_and, Nat.add_right_cancel_iff] at hxy
    exact Prod.ext (Fin.ext hxy.1) (Fin.ext hxy.2)

private theorem fieldEmbed_range {π : TransitionParams} (r : π.R) (v : Var π) :
    v ∈ Set.range (fieldEmbed r) ↔ v.r = (r : ℕ) := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro h
    have hj : v.j < π.d r := h ▸ v.j_lt
    obtain ⟨_, _, ha, har⟩ := TransitionParams.mem_varSet.mp v.2
    change 0 < v.a at ha
    change v.a < v.r at har
    refine ⟨(⟨v.j, hj⟩, ⟨v.a - 1, by omega⟩), Subtype.ext ?_⟩
    change (((r : ℕ), v.j, v.a - 1 + 1) : ℕ × ℕ × ℕ) = v.1
    have h' : (r : ℕ) = v.1.1 := h.symm
    rw [h', show v.a - 1 + 1 = v.a by omega]
    rfl

private noncomputable def fieldSlice {π : TransitionParams} (r : π.R) (I : Finset (Var π)) :
    Finset (FieldPair π r) :=
  I.preimage (fieldEmbed r) (fieldEmbed r).injective.injOn

private theorem card_fieldSlice {π : TransitionParams} (r : π.R) (I : Finset (Var π)) :
    (fieldSlice r I).card = (I.filter fun v => v.r = (r : ℕ)).card := by
  classical
  rw [fieldSlice, card_preimage]
  congr 1
  ext v
  simp only [mem_filter, fieldEmbed_range]

private noncomputable def assembleFields {π : TransitionParams} (s : (r : π.R) → Finset (FieldPair π r)) :
    Finset (Var π) :=
  univ.biUnion fun r => (s r).map (fieldEmbed r)

private theorem mem_assembleFields {π : TransitionParams} {s : (r : π.R) → Finset (FieldPair π r)}
    {v : Var π} :
    v ∈ assembleFields s ↔ ∃ (r : π.R) (x : FieldPair π r), x ∈ s r ∧ fieldEmbed r x = v := by
  simp [assembleFields]

private theorem slice_assembleFields {π : TransitionParams}
    (s : (r : π.R) → Finset (FieldPair π r)) (r : π.R) :
    fieldSlice r (assembleFields s) = s r := by
  ext x
  rw [fieldSlice, mem_preimage, mem_assembleFields]
  constructor
  · rintro ⟨r', y, hy, he⟩
    have hr : r' = r := Subtype.ext (congrArg Var.r he)
    subst r'
    exact (fieldEmbed r).injective he ▸ hy
  · intro hx
    exact ⟨r, x, hx, rfl⟩

private theorem assembleFields_slices {π : TransitionParams} (I : Finset (Var π)) :
    assembleFields (fun r => fieldSlice r I) = I := by
  ext v
  rw [mem_assembleFields]
  constructor
  · rintro ⟨r, x, hx, rfl⟩
    exact mem_preimage.mp hx
  · intro hv
    let r : π.R := ⟨v.r, (TransitionParams.mem_varSet.mp v.2).1⟩
    obtain ⟨x, hx⟩ := (fieldEmbed_range r v).mpr rfl
    exact ⟨r, x, mem_preimage.mpr (hx ▸ hv), hx⟩

private theorem mem_dictionary_iff_injOn {π : TransitionParams} {I : Finset (Var π)} :
    I ∈ dictionary π ↔
      (∀ r ∈ π.R, (I.filter fun v => v.r = r).card ≤ π.g r) ∧
      Set.InjOn (fun v => (v.r, v.j)) (I : Set (Var π)) := by
  classical
  simp [dictionary, card_image_iff]

private noncomputable def dictionaryEquiv (π : TransitionParams) :
    ↥(dictionary π) ≃ ((r : π.R) → ↥(fieldSets (Fin (π.d r)) (Fin ((r : ℕ) - 1)) (π.g r))) where
  toFun I r := ⟨fieldSlice r I.1, by
    obtain ⟨hc, hi⟩ := mem_dictionary_iff_injOn.mp I.2
    apply mem_fieldSets.mpr
    refine ⟨by rw [card_fieldSlice]; exact hc r r.2, ?_⟩
    intro x hx y hy he
    apply (fieldEmbed r).injective
    exact hi (mem_preimage.mp hx) (mem_preimage.mp hy) (Prod.ext rfl (congrArg Fin.val he))⟩
  invFun s := ⟨assembleFields (fun r => (s r).1), by
    apply mem_dictionary_iff_injOn.mpr
    constructor
    · intro p hp
      let r : π.R := ⟨p, hp⟩
      have h := (mem_fieldSets.mp (s r).2).1
      rw [← slice_assembleFields (fun r => (s r).1)] at h
      rwa [card_fieldSlice] at h
    · intro x hx y hy hxy
      obtain ⟨r, x', hx', rfl⟩ := mem_assembleFields.mp hx
      obtain ⟨r', y', hy', rfl⟩ := mem_assembleFields.mp hy
      have hr : r = r' := Subtype.ext (congrArg Prod.fst hxy)
      subst r'
      have hj : x'.1 = y'.1 := Fin.ext (congrArg Prod.snd hxy)
      exact congrArg (fieldEmbed r) ((mem_fieldSets.mp (s r).2).2 hx' hy' hj)⟩
  left_inv I := Subtype.ext (assembleFields_slices I.1)
  right_inv s := funext fun r => Subtype.ext (slice_assembleFields (fun r => (s r).1) r)

/-- Count dictionary monomials field by field, then count labelled coordinate supports by size. -/
theorem lem_dictionary_count : Statements.lem_dictionary_count := by
  intro π
  classical
  rw [numMonomials, ← Fintype.card_coe, Fintype.card_congr (dictionaryEquiv π), Fintype.card_pi]
  simp only [Fintype.card_coe, fieldSets_card, Fintype.card_fin]
  exact prod_coe_sort π.R (fun r => ∑ j ∈ range (π.g r + 1), (π.d r).choose j * (r - 1) ^ j)

end LevelledHE

end
