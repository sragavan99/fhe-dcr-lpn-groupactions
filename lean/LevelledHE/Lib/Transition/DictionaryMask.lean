module

public import LevelledHE.Defs.Transition

/-! A dictionary term is witnessed by assigning its selected entries and setting all others to zero. -/

@[expose] public section

namespace LevelledHE.Lib.Transition

open MvPolynomial

variable {π : TransitionParams}

theorem boolEval_monomialOf_eq_ite {σ R : Type*} [CommSemiring R]
    (z : σ → Bool) (I : Finset σ) :
    boolEval z (monomialOf I : MvPolynomial σ R) = if ∀ v ∈ I, z v then 1 else 0 := by
  classical
  simp only [boolEval, monomialOf, map_prod, eval_X]
  split_ifs with h
  · apply Finset.prod_eq_one
    intro v hv
    rw [ite_eq_left (h v hv)]
  · push Not at h
    obtain ⟨v, hv, hfalse⟩ := h
    exact Finset.prod_eq_zero hv (ite_eq_right hfalse)

/-- The pair of field and coordinate identifying the mask entry read by an indicator. -/
def indicatorCoordinate (v : Var π) : ℕ × ℕ := (v.r, v.j)

/-- Two indicators that read the same mask entry can both be true only if they are equal. -/
private theorem eq_of_true_at_coordinate (f : Mask π) {v u : Var π}
    (hcoord : indicatorCoordinate v = indicatorCoordinate u)
    (hv : truePoint f v) (hu : truePoint f u) : v = u := by
  rcases v with ⟨⟨r, j, a⟩, hvvar⟩
  rcases u with ⟨⟨s, k, b⟩, huvar⟩
  change (r, j) = (s, k) at hcoord
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcoord
  change decide (f r ⟨j, _⟩ = (a : ZMod r)) = true at hv
  change decide (f r ⟨j, _⟩ = (b : ZMod r)) = true at hu
  have ha : a < r := (TransitionParams.mem_varSet.mp hvvar).2.2.2
  have hb : b < r := (TransitionParams.mem_varSet.mp huvar).2.2.2
  have heq : (a : ZMod r) = b := (of_decide_eq_true hv).symm.trans (of_decide_eq_true hu)
  have he : a = b := by
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val heq
  subst b
  rfl

private theorem truePoint_entry_ne_zero (f : Mask π) {v : Var π}
    (hv : truePoint f v) : f v.r v.jFin ≠ 0 := by
  have htrue : f v.r v.jFin = (v.a : ZMod v.r) := of_decide_eq_true hv
  have ⟨ha₀, ha⟩ := (TransitionParams.mem_varSet.mp v.2).2.2
  intro hz
  exact Nat.not_dvd_of_pos_of_lt ha₀ ha ((ZMod.natCast_eq_zero_iff _ _).mp (htrue.symm.trans hz))

private theorem coordinate_image_card {I : Finset (Var π)}
    (hinj : (I : Set (Var π)).InjOn indicatorCoordinate) (r : ℕ) :
    ((I.filter fun v => v.r = r).image Var.j).card = (I.filter fun v => v.r = r).card := by
  apply Finset.card_image_of_injOn
  intro v hv u hu hju
  have hv' := Finset.mem_filter.mp (show v ∈ I.filter (fun v => v.r = r) from hv)
  have hu' := Finset.mem_filter.mp (show u ∈ I.filter (fun v => v.r = r) from hu)
  exact hinj hv'.1 hu'.1 (Prod.ext (hv'.2.trans hu'.2.symm) hju)

private theorem field_card_le_d {I : Finset (Var π)}
    (hinj : (I : Set (Var π)).InjOn indicatorCoordinate) (r : ℕ) :
    (I.filter fun v => v.r = r).card ≤ π.d r := by
  rw [← coordinate_image_card hinj r, ← Finset.card_range (π.d r)]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_range.mpr ((Finset.mem_filter.mp hv).2 ▸ v.j_lt)

private theorem field_card_le_weight {I : Finset (Var π)} {f : Mask π}
    (h : ∀ v ∈ I, truePoint f v) (r : ℕ) :
    (I.filter fun v => v.r = r).card ≤ weight (f r) := by
  classical
  have hinj : (I : Set (Var π)).InjOn indicatorCoordinate :=
    fun _ hv _ hu he => eq_of_true_at_coordinate f he (h _ hv) (h _ hu)
  rw [← coordinate_image_card hinj r]
  let nonzero := (Finset.univ : Finset (Fin (π.d r))).filter fun j => f r j ≠ 0
  change ((I.filter fun v => v.r = r).image Var.j).card ≤ nonzero.card
  rw [← Finset.card_image_of_injective nonzero Fin.val_injective]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
  have ⟨hvI, hvr⟩ := Finset.mem_filter.mp hv
  have hentry := truePoint_entry_ne_zero f (h v hvI)
  rcases v with ⟨⟨s, j, a⟩, hvvar⟩
  change s = r at hvr
  subst r
  exact Finset.mem_image.mpr ⟨⟨j, (TransitionParams.mem_varSet.mp hvvar).2.1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hentry⟩, rfl⟩

open Classical in
private noncomputable def maskOfIndices (I : Finset (Var π)) : Mask π :=
  fun r j => if h : ∃ v ∈ I, indicatorCoordinate v = (r, j.val) then
    ((h.choose).a : ZMod r) else 0

private theorem maskOfIndices_true {I : Finset (Var π)}
    (hinj : (I : Set (Var π)).InjOn indicatorCoordinate) {v : Var π} (hv : v ∈ I) :
    truePoint (maskOfIndices I) v = true := by
  have hpair : ∃ u ∈ I, indicatorCoordinate u = (v.r, v.jFin.val) := ⟨v, hv, rfl⟩
  have he : hpair.choose = v := hinj hpair.choose_spec.1 hv hpair.choose_spec.2
  simp only [truePoint, maskOfIndices, dite_eq_left hpair, he, decide_true]

private theorem maskOfIndices_weight_le (I : Finset (Var π)) (r : ℕ) :
    weight (maskOfIndices I r) ≤ (I.filter fun v => v.r = r).card := by
  classical
  let nonzero := (Finset.univ : Finset (Fin (π.d r))).filter fun j => maskOfIndices I r j ≠ 0
  change nonzero.card ≤ (I.filter fun v => v.r = r).card
  rw [← Finset.card_image_of_injective nonzero Fin.val_injective]
  apply Finset.card_le_card (t := (I.filter fun v => v.r = r).image Var.j) ?_ |>.trans
    Finset.card_image_le
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  have hnonzero := (Finset.mem_filter.mp hi).2
  unfold maskOfIndices at hnonzero
  split at hnonzero
  · rename_i h
    obtain ⟨hv, hcoord⟩ := h.choose_spec
    exact Finset.mem_image.mpr ⟨h.choose, Finset.mem_filter.mpr ⟨hv, congrArg Prod.fst hcoord⟩,
      congrArg Prod.snd hcoord⟩
  · exact False.elim (hnonzero rfl)

/-- A term vanishes on the admissible masks precisely when it repeats a mask entry or exceeds a
field's weight bound. -/
theorem vanishing_monomial_iff (I : Finset (Var π)) :
    (∀ f : Mask π, f.Admissible → boolEval (truePoint f) (monomialOf I) = (0 : ℤ)) ↔
      ∃ r ∈ π.R, (∃ v ∈ I, ∃ u ∈ I, v.r = r ∧ u.r = r ∧ v.j = u.j ∧ v ≠ u) ∨
        π.w r < (I.filter fun v => v.r = r).card := by
  classical
  constructor
  · intro hvan
    by_contra! h
    have hinj : (I : Set (Var π)).InjOn indicatorCoordinate := by
      intro v hv u hu he
      have hr : v.r ∈ π.R := (TransitionParams.mem_varSet.mp v.2).1
      exact (h v.r hr).1 v hv u hu rfl (congrArg Prod.fst he).symm (congrArg Prod.snd he)
    have hadm : (maskOfIndices I).Admissible := fun r hr =>
      (maskOfIndices_weight_le I r).trans (h r hr).2
    have hzero := hvan (maskOfIndices I) hadm
    rw [boolEval_monomialOf_eq_ite, ite_eq_left (fun _ hv => maskOfIndices_true hinj hv)] at hzero
    exact one_ne_zero hzero
  · rintro ⟨r, hr, h⟩ f hf
    rw [boolEval_monomialOf_eq_ite]
    apply ite_eq_right
    intro htrue
    rcases h with ⟨v, hv, u, hu, hvr, hur, hj, hne⟩ | hcap
    · apply hne
      exact eq_of_true_at_coordinate f (Prod.ext (hvr.trans hur.symm) hj) (htrue v hv) (htrue u hu)
    · exact hcap.not_ge ((field_card_le_weight htrue r).trans (hf r hr))

theorem vanishing_monomial_mono {I J : Finset (Var π)} (hIJ : I ⊆ J)
    (hI : ∀ f : Mask π, f.Admissible → boolEval (truePoint f) (monomialOf I) = (0 : ℤ)) :
    ∀ f : Mask π, f.Admissible → boolEval (truePoint f) (monomialOf J) = (0 : ℤ) := by
  classical
  intro f hf
  have hz := hI f hf
  rw [boolEval_monomialOf_eq_ite] at hz ⊢
  refine ite_eq_right fun htrue => ?_
  rw [ite_eq_left (fun v hv => htrue v (hIJ hv))] at hz
  exact one_ne_zero hz

/-- With the per-field degree bound, dictionary membership is exactly nonvanishing. -/
theorem mem_dictionary_iff_nonvanishing (I : Finset (Var π))
    (hdeg : ∀ r ∈ π.R, (I.filter fun v => v.r = r).card ≤ 4 * π.W r) :
    I ∈ dictionary π ↔
      ¬ (∀ f : Mask π, f.Admissible → boolEval (truePoint f) (monomialOf I) = (0 : ℤ)) := by
  rw [vanishing_monomial_iff]
  push Not
  simp only [dictionary, Finset.mem_filter, Finset.mem_univ, true_and]
  change ((∀ r ∈ π.R, _ ≤ π.g r) ∧
    (I.image indicatorCoordinate).card = I.card) ↔ _
  rw [Finset.card_image_iff]
  constructor
  · rintro ⟨hg, hinj⟩ r hr
    refine ⟨?_, (hg r hr).trans (min_le_right _ _ |>.trans (min_le_left _ _))⟩
    intro v hv u hu hvr hur hj
    exact hinj hv hu (Prod.ext (hvr.trans hur.symm) hj)
  · intro h
    have hinj : (I : Set (Var π)).InjOn indicatorCoordinate := by
      intro v hv u hu he
      have hr : v.r ∈ π.R := (TransitionParams.mem_varSet.mp v.2).1
      exact (h v.r hr).1 v hv u hu rfl (congrArg Prod.fst he).symm (congrArg Prod.snd he)
    exact ⟨fun r hr => le_min (hdeg r hr)
      (le_min (h r hr).2 (field_card_le_d hinj r)), hinj⟩

end LevelledHE.Lib.Transition

end
