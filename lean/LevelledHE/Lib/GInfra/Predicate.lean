module

public import LevelledHE.Lib.GInfra.PredicateAlgebra
public import LevelledHE.Lib.GRead.MultilinearEval

@[expose] public section

namespace LevelledHE.Lib.GInfra

open LevelledHE.G LevelledHE.Lib.GRead Std

private def coefficientCongruent (modulus : ℕ) (p q : MultilinearPolynomial ℤ) : Prop :=
  ∀ mask, (p.getD mask 0 : ZMod modulus) = (q.getD mask 0 : ZMod modulus)

private theorem coefficientCongruent_empty (modulus : ℕ) :
    coefficientCongruent modulus ∅ ∅ :=
  fun _ => rfl

private theorem coefficientCongruent_addTerm {modulus : ℕ} {p q : MultilinearPolynomial ℤ}
    (h : coefficientCongruent modulus p q) (key : ℕ) {a b : ℤ}
    (hab : (a : ZMod modulus) = (b : ZMod modulus)) :
    coefficientCongruent modulus (p.addTerm (· % (modulus : ℤ)) key a) (q.addTerm id key b) := by
  intro k
  rw [getD_addTerm, getD_addTerm]
  by_cases he : key = k
  · simp only [he, ite_true, id_eq, ZMod.intCast_mod, Int.cast_add, h k, hab]
  · simp only [he, ite_false, h k]

private theorem coefficientCongruent_map {modulus : ℕ} {p q : MultilinearPolynomial ℤ}
    (h : coefficientCongruent modulus p q) (f g : ℤ → ℤ) (hf : f 0 = 0) (hg : g 0 = 0)
    (hfg : ∀ a b : ℤ, (a : ZMod modulus) = (b : ZMod modulus) → (f a : ZMod modulus) = (g b : ZMod modulus)) :
    coefficientCongruent modulus (p.mapCoefficients f) (q.mapCoefficients g) := by
  intro k
  rw [getD_mapCoefficients hf, getD_mapCoefficients hg]
  exact hfg _ _ (h k)

private theorem coefficientCongruent_add {modulus : ℕ} {p q u v : MultilinearPolynomial ℤ}
    (h₁ : coefficientCongruent modulus p q) (h₂ : coefficientCongruent modulus u v) :
    coefficientCongruent modulus (p.add (· % (modulus : ℤ)) u) (q.add id v) := by
  intro k
  let f := (Int.castRingHom (ZMod modulus)).toAddMonoidHom
  change f ((p.add (· % (modulus : ℤ)) u).getD k 0) = f ((q.add id v).getD k 0)
  rw [add_coefficient_hom f _ (fun t => ZMod.intCast_mod t modulus),
    add_coefficient_hom f id (fun _ => rfl), show f (p.getD k 0) = f (q.getD k 0) from h₁ k,
    show f (u.getD k 0) = f (v.getD k 0) from h₂ k]

private theorem coefficientCongruent_mul {modulus : ℕ} {p q u v : MultilinearPolynomial ℤ}
    (h₁ : coefficientCongruent modulus p q) (h₂ : coefficientCongruent modulus u v) :
    coefficientCongruent modulus (p.mul (· % (modulus : ℤ)) u) (q.mul id v) := by
  intro k
  let f := Int.castRingHom (ZMod modulus)
  let left := p.keys.toFinset ∪ q.keys.toFinset
  let right := u.keys.toFinset ∪ v.keys.toFinset
  change f ((p.mul (· % (modulus : ℤ)) u).getD k 0) = f ((q.mul id v).getD k 0)
  rw [mul_coefficient_hom f _ (fun t => ZMod.intCast_mod t modulus) p u k left right
    Finset.subset_union_left Finset.subset_union_left,
    mul_coefficient_hom f id (fun _ => rfl) q v k left right
    Finset.subset_union_right Finset.subset_union_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show f (p.getD i 0) = f (q.getD i 0) from h₁ i,
    show f (u.getD j 0) = f (v.getD j 0) from h₂ j]

private theorem foldl_rel {A B C : Type} (rel : B → C → Prop) (l : List A)
    (f : B → A → B) (g : C → A → C) (left : B) (right : C) (h : rel left right)
    (step : ∀ (a : A) b c, rel b c → rel (f b a) (g c a)) :
    rel (l.foldl f left) (l.foldl g right) := by
  induction l generalizing left right with
  | nil => exact h
  | cons a rest ih => exact ih _ _ (step a _ _ h)

private theorem coefficientCongruent_powers {modulus : ℕ} {p q : MultilinearPolynomial ℤ}
    (h : coefficientCongruent modulus p q) (max : ℕ) (i : ℕ) :
    coefficientCongruent modulus ((p.powers (· % (modulus : ℤ)) max)[i]?.getD ∅)
      ((q.powers id max)[i]?.getD ∅) := by
  let rel (a b : Array (MultilinearPolynomial ℤ)) :=
    a.size = b.size ∧ ∀ j : ℕ, coefficientCongruent modulus (a[j]?.getD ∅) (b[j]?.getD ∅)
  let l : MultilinearPolynomial ℤ := (∅ : MultilinearPolynomial ℤ).addTerm (· % (modulus : ℤ)) 0 1
  let r : MultilinearPolynomial ℤ := (∅ : MultilinearPolynomial ℤ).addTerm id 0 1
  have hstart : rel #[l] #[r] := by
    refine ⟨rfl, fun j => ?_⟩
    cases j with
    | zero =>
      exact coefficientCongruent_addTerm (coefficientCongruent_empty modulus) 0 rfl
    | succ j =>
      rw [Array.getElem?_eq_none (xs := #[l]) (by change 1 ≤ j + 1; omega),
        Array.getElem?_eq_none (xs := #[r]) (by change 1 ≤ j + 1; omega)]
      exact coefficientCongruent_empty modulus
  have hs (j : ℕ) (a b : Array (MultilinearPolynomial ℤ)) (hab : rel a b) :
      rel (a.push ((a[j]?.getD ∅).mul (· % (modulus : ℤ)) p))
        (b.push ((b[j]?.getD ∅).mul id q)) := by
    refine ⟨by simp only [Array.size_push, hab.1], fun k => ?_⟩
    rw [Array.getElem?_push, Array.getElem?_push, ← hab.1]
    by_cases he : k = a.size
    · simp only [he, ite_true, Option.getD_some]
      exact coefficientCongruent_mul (hab.2 j) h
    · simpa only [he, ite_false] using hab.2 k
  exact (foldl_rel rel (List.range max) _ _ #[l] #[r] hstart hs).2 i

private theorem coefficientCongruent_neg {modulus : ℕ} {p q : MultilinearPolynomial ℤ}
    (h : coefficientCongruent modulus p q) :
    coefficientCongruent modulus (p.mapCoefficients (fun a => -a % (modulus : ℤ)))
      (q.mapCoefficients (fun a => id (-a))) :=
  coefficientCongruent_map h _ _ (by simp) (by simp) fun a b hab => by
    simp only [id_eq, ZMod.intCast_mod, Int.cast_neg, hab]

private theorem coefficientCongruent_fermatLift {b modulus : ℕ} (predicate : ResiduePredicate b) :
    coefficientCongruent modulus (predicate.fermatLift (· % (modulus : ℤ))) (predicate.fermatLift id) := by
  unfold ResiduePredicate.fermatLift
  let rel := coefficientCongruent modulus
  have hlinear : rel
      ((List.finRange b).foldl (fun sum i => sum.addTerm (· % (modulus : ℤ)) (2 ^ i.val) (predicate.weights i)) ∅)
      ((List.finRange b).foldl (fun sum i => sum.addTerm id (2 ^ i.val) (predicate.weights i)) ∅) :=
    foldl_rel rel _ _ _ _ _ (coefficientCongruent_empty modulus)
      (fun i _ _ h => coefficientCongruent_addTerm h (2 ^ i.val) rfl)
  apply foldl_rel rel _ _ _ _ _ (coefficientCongruent_empty modulus)
  intro y p q h
  by_cases hy : predicate.test y = true
  · simp only [hy, ite_true]
    exact coefficientCongruent_add (coefficientCongruent_addTerm h 0 rfl)
      (coefficientCongruent_neg (coefficientCongruent_powers
        (coefficientCongruent_addTerm hlinear 0 rfl) _ _))
  · simpa only [hy, Bool.false_eq_true, ite_false] using h

private theorem coefficientCongruent_amplify {modulus kappa : ℕ} {p q : MultilinearPolynomial ℤ}
    (h : coefficientCongruent modulus p q) :
    coefficientCongruent modulus (amplifyPredicate kappa (· % (modulus : ℤ)) p)
      (amplifyPredicate kappa id q) := by
  unfold amplifyPredicate
  let degree := 2 * kappa - 1
  let rel := coefficientCongruent modulus
  have hc : rel ((p.mapCoefficients (fun a => -a % (modulus : ℤ))).addTerm (· % (modulus : ℤ)) 0 1)
      ((q.mapCoefficients (fun a => id (-a))).addTerm id 0 1) :=
    coefficientCongruent_addTerm (coefficientCongruent_neg h) 0 rfl
  apply foldl_rel rel _ _ _ _ _ (coefficientCongruent_empty modulus)
  intro i a b hab
  apply coefficientCongruent_add hab
  refine coefficientCongruent_map (coefficientCongruent_mul
    (coefficientCongruent_powers h degree i) (coefficientCongruent_powers hc degree (degree - i)))
    _ _ (by simp) (by simp) ?_
  intro x y hxy
  simp only [id_eq, ZMod.intCast_mod, Int.cast_mul, hxy]

private def predicateNumerator {b : ℕ} (predicate : ResiduePredicate b) (kappa : ℕ)
    (reduce : ℤ → ℤ) (p : MultilinearPolynomial ℚ) : MultilinearPolynomial ℤ :=
  let d := predicate.prime ^ kappa
  let rounded := p.mapCoefficients (fun a => reduce (roundDown ((d : ℚ) * a)))
  rounded.mul reduce (amplifyPredicate kappa reduce (predicate.fermatLift reduce))

private theorem predicateNumerator_congr {b : ℕ} (predicate : ResiduePredicate b) (kappa : ℕ)
    (p : MultilinearPolynomial ℚ) :
    let d := predicate.prime ^ kappa
    coefficientCongruent d (predicateNumerator predicate kappa (· % (d : ℤ)) p)
      (predicateNumerator predicate kappa id p) := by
  dsimp only
  refine coefficientCongruent_mul (fun mask => ?_) (coefficientCongruent_amplify
    (coefficientCongruent_fermatLift predicate))
  rw [getD_mapCoefficients, getD_mapCoefficients]
  · simp only [ZMod.intCast_mod, id_eq]
  · norm_num [roundDown]
  · norm_num [roundDown]

private theorem reduced_mul_range (d : ℕ) (hd : 0 < d) (p q : MultilinearPolynomial ℤ) (m : ℕ) :
    let a := (p.mul (· % (d : ℤ)) q).getD m 0
    0 ≤ a ∧ a < (d : ℤ) := by
  let bounded (r : MultilinearPolynomial ℤ) := 0 ≤ r.getD m 0 ∧ r.getD m 0 < (d : ℤ)
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hstep (r : MultilinearPolynomial ℤ) (hr : bounded r) (i : ℕ) (c : ℤ) :
      bounded (r.addTerm (· % (d : ℤ)) i c) := by
    unfold bounded
    rw [getD_addTerm]
    split
    · exact ⟨Int.emod_nonneg _ hd'.ne', Int.emod_lt_of_pos _ hd'⟩
    · exact hr
  change bounded (p.mul (· % (d : ℤ)) q)
  rw [MultilinearPolynomial.mul, TreeMap.foldl_eq_foldl_toList]
  apply foldl_preserves
  · simpa only [bounded, TreeMap.getD_emptyc, _root_.le_refl, true_and] using hd'
  · intro x _ r hr
    rw [TreeMap.foldl_eq_foldl_toList]
    exact foldl_preserves _ _ r hr (fun y _ acc hacc => hstep acc hacc (x.1 ||| y.1) (x.2 * y.2))

private theorem getD_ne_zero_of_mem_map {R S : Type} [Zero R] [Zero S] [DecidableEq S]
    {p : MultilinearPolynomial R} {f : R → S} (hf : f 0 = 0) (m : ℕ)
    (hm : m ∈ p.mapCoefficients f) : (p.mapCoefficients f).getD m 0 ≠ 0 := by
  rw [TreeMap.mem_iff_isSome_getElem?, getElem?_mapCoefficients] at hm
  rw [getD_mapCoefficients hf, TreeMap.getD_eq_getD_getElem?]
  cases h : p[m]? with
  | none => simp [h] at hm
  | some x =>
    by_cases hx : f x = 0
    · simp [h, hx] at hm
    · exact hx

private theorem predicate_coefficient {b : ℕ} (predicate : ResiduePredicate b) (kappa : ℕ)
    (reduce : ℤ → ℤ) (p : MultilinearPolynomial ℚ) (m : ℕ) :
    (multiplyPredicateWith predicate kappa reduce p).getD m 0 =
      ((predicateNumerator predicate kappa reduce p).getD m 0 : ℚ) / (predicate.prime ^ kappa : ℕ) := by
  change ((predicateNumerator predicate kappa reduce p).mapCoefficients
    (fun n : ℤ => (n : ℚ) / (predicate.prime ^ kappa : ℕ))).getD m 0 = _
  rw [getD_mapCoefficients (by simp)]

/-- Reducing the integer numerators changes each rational coefficient by an integer. -/
theorem multiplyPredicate_mod_coefficient {b : ℕ} (predicate : ResiduePredicate b) (kappa : ℕ)
    (p : MultilinearPolynomial ℚ) (m : ℕ) (hd : 0 < predicate.prime ^ kappa) :
    ∃ z : ℤ,
      (multiplyPredicateWith predicate kappa (· % (predicate.prime : ℤ) ^ kappa) p).getD m 0 =
        (multiplyPredicate predicate kappa p).getD m 0 + (z : ℚ) := by
  let d := predicate.prime ^ kappa
  let a := (predicateNumerator predicate kappa (· % (d : ℤ)) p).getD m 0
  let c := (predicateNumerator predicate kappa id p).getD m 0
  have heq : (a : ZMod d) = (c : ZMod d) := predicateNumerator_congr predicate kappa p m
  have hz : (d : ℤ) ∣ a - c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [heq])
  obtain ⟨z, hz⟩ := hz
  refine ⟨z, ?_⟩
  rw [multiplyPredicate, predicate_coefficient, predicate_coefficient, ← Int.natCast_pow]
  change (a : ℚ) / (d : ℕ) = (c : ℚ) / (d : ℕ) + (z : ℚ)
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hz' : (a : ℚ) - c = (d : ℚ) * (z : ℚ) := by exact_mod_cast hz
  apply (div_eq_iff hd').mpr
  rw [add_mul, div_mul_cancel₀ _ hd']
  linarith

/-- Reducing the integer numerators can only remove keys from the exact product. -/
theorem multiplyPredicate_mod_support {b : ℕ} (predicate : ResiduePredicate b) (kappa : ℕ)
    (p : MultilinearPolynomial ℚ) (hd : 0 < predicate.prime ^ kappa) (m : ℕ) :
    m ∈ multiplyPredicateWith predicate kappa (· % (predicate.prime : ℤ) ^ kappa) p →
      m ∈ multiplyPredicate predicate kappa p := by
  let d := predicate.prime ^ kappa
  let a := (predicateNumerator predicate kappa (· % (d : ℤ)) p).getD m 0
  let c := (predicateNumerator predicate kappa id p).getD m 0
  intro hm
  by_contra h
  have hzero := TreeMap.getD_eq_fallback (fallback := (0 : ℚ)) h
  rw [multiplyPredicate, predicate_coefficient] at hzero
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc : c = 0 := by exact_mod_cast (div_eq_zero_iff.mp hzero).resolve_right hd'
  have heq : (a : ZMod d) = (c : ZMod d) := predicateNumerator_congr predicate kappa p m
  have hz : a % (d : ℤ) = 0 := by
    simpa only [hc, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero] using heq
  have ha : 0 ≤ a ∧ a < (d : ℤ) := reduced_mul_range d hd _ _ m
  rw [Int.emod_eq_of_lt ha.1 ha.2] at hz
  rw [← Int.natCast_pow] at hm
  change m ∈ (predicateNumerator predicate kappa (· % (d : ℤ)) p).mapCoefficients
    (fun n : ℤ => (n : ℚ) / (d : ℕ)) at hm
  have hn := getD_ne_zero_of_mem_map (by simp) m hm
  rw [getD_mapCoefficients (by simp)] at hn
  exact hn (by change (a : ℚ) / (d : ℕ) = 0; simp [hz])

/-- The degree bound for the exact product is inherited by the reduced product. -/
theorem multiplyPredicate_mod_bounded {b degree : ℕ} (predicate : ResiduePredicate b) (kappa : ℕ)
    (p : MultilinearPolynomial ℚ) (hd : 0 < predicate.prime ^ kappa)
    (h : (multiplyPredicate predicate kappa p).Bounded b degree) :
    (multiplyPredicateWith predicate kappa (· % (predicate.prime : ℤ) ^ kappa) p).Bounded b degree := by
  intro m hm
  exact h m (TreeMap.mem_keys.mpr (multiplyPredicate_mod_support predicate kappa p hd m
    (TreeMap.mem_keys.mp hm)))

/-- At any actor's bits the reduced and exact predicate products differ by an integer. -/
theorem multiplyPredicate_mod_eval {b : ℕ} (predicate : ResiduePredicate b) (kappa : ℕ)
    (p : MultilinearPolynomial ℚ) (actor : ℕ) (hd : 0 < predicate.prime ^ kappa) :
    ∃ z : ℤ,
      (multiplyPredicateWith predicate kappa (· % (predicate.prime : ℤ) ^ kappa) p).eval actor =
        (multiplyPredicate predicate kappa p).eval actor + (z : ℚ) := by
  classical
  let a := multiplyPredicateWith predicate kappa (· % (predicate.prime : ℤ) ^ kappa) p
  let c := multiplyPredicate predicate kappa p
  let keys := a.keys.toFinset ∪ c.keys.toFinset
  choose z hz using fun m => multiplyPredicate_mod_coefficient predicate kappa p m hd
  refine ⟨∑ m ∈ keys, if m &&& actor = m then z m else 0, ?_⟩
  change a.eval actor = c.eval actor + _
  rw [eval_eq_sum_of_subset a actor (s := keys) Finset.subset_union_left,
    eval_eq_sum_of_subset c actor (s := keys) Finset.subset_union_right, Int.cast_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m &&& actor = m
  · simpa only [hm, ite_true] using hz m
  · simp [hm]

end LevelledHE.Lib.GInfra
end
