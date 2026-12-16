module

public import LevelledHE.Defs.G.Predicate
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Std

section Maps

variable {R S : Type} {p q : MultilinearPolynomial R}

theorem getD_addTerm [Zero R] [Add R] [DecidableEq R] (reduce : R → R)
    (p : MultilinearPolynomial R) (k m : ℕ) (a : R) :
    (p.addTerm reduce k a).getD m 0 =
      if k = m then reduce (p.getD k 0 + a) else p.getD m 0 := by
  by_cases h : reduce (p.getD k 0 + a) = 0
  · simp [MultilinearPolynomial.addTerm, h, TreeMap.getD_erase]
  · simp [MultilinearPolynomial.addTerm, h, TreeMap.getD_insert]

theorem mem_addTerm [Zero R] [Add R] [DecidableEq R] {reduce : R → R}
    {k m : ℕ} {a : R} (h : m ∈ p.addTerm reduce k a) : m = k ∨ m ∈ p := by
  dsimp only [MultilinearPolynomial.addTerm] at h
  split at h
  · exact Or.inr (TreeMap.mem_of_mem_erase h)
  · exact (TreeMap.mem_insert.mp h).imp_left fun he => (_root_.compare_eq_iff_eq.mp he).symm

theorem mem_of_toList {m : ℕ} {a : R} (h : (m, a) ∈ p.toList) : m ∈ p :=
  TreeMap.mem_keys.mp (TreeMap.map_fst_toList_eq_keys (t := p) ▸ List.mem_map_of_mem (f := Prod.fst) h)

theorem getD_of_mem_toList {m : ℕ} {a fallback : R} (h : (m, a) ∈ p.toList) :
    p.getD m fallback = a := by
  rw [TreeMap.getD_eq_getD_getElem?, TreeMap.mem_toList_iff_getElem?_eq_some.mp h, Option.getD_some]

private def mapEntry [Zero S] [DecidableEq S] (f : R → S)
    (acc : MultilinearPolynomial S) (x : ℕ × R) : MultilinearPolynomial S :=
  if f x.2 = 0 then acc else acc.insert x.1 (f x.2)

private theorem fold_map_getElem?_of_not_mem [Zero S] [DecidableEq S] (f : R → S)
    (l : List (ℕ × R)) (acc : MultilinearPolynomial S) (m : ℕ) (hm : m ∉ l.map Prod.fst) :
    (l.foldl (mapEntry f) acc)[m]? = acc[m]? := by
  induction l generalizing acc with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hm
    rw [List.foldl_cons, ih _ hm.2, mapEntry]
    split
    · rfl
    · simp [TreeMap.getElem?_insert, Ne.symm hm.1]

private theorem fold_map_getElem?_of_mem [Zero S] [DecidableEq S] (f : R → S)
    (l : List (ℕ × R)) (acc : MultilinearPolynomial S) {m : ℕ} {a : R}
    (hl : (l.map Prod.fst).Nodup) (hm : (m, a) ∈ l) :
    (l.foldl (mapEntry f) acc)[m]? = if f a = 0 then acc[m]? else some (f a) := by
  induction l generalizing acc with
  | nil => simp at hm
  | cons x l ih =>
    rw [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp hm with he | hm
    · subst x
      rw [fold_map_getElem?_of_not_mem f _ _ _ hl.1, mapEntry]
      split <;> simp
    · rw [ih _ hl.2 hm, mapEntry]
      have hx : x.1 ≠ m := by
        intro he
        exact hl.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) hm)
      by_cases hfx : f x.2 = 0
      · rw [ite_eq_left hfx]
      · rw [ite_eq_right hfx, TreeMap.getElem?_insert]
        simp [hx]

theorem getElem?_mapCoefficients [Zero S] [DecidableEq S] (f : R → S) (p : MultilinearPolynomial R)
    (m : ℕ) :
    (p.mapCoefficients f)[m]? = p[m]?.bind (fun a => if f a = 0 then none else some (f a)) := by
  rw [MultilinearPolynomial.mapCoefficients, TreeMap.foldl_eq_foldl_toList]
  change (p.toList.foldl (mapEntry f) ∅)[m]? = _
  cases h : p[m]? with
  | none =>
    have hn : m ∉ p := fun hm => by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (TreeMap.mem_iff_isSome_getElem?.mp hm)
      simp [h] at ha
    rw [fold_map_getElem?_of_not_mem]
    · simp
    · simpa using hn
  | some a =>
    have ha := TreeMap.mem_toList_iff_getElem?_eq_some.mpr h
    rw [fold_map_getElem?_of_mem f _ _ (by simpa using p.nodup_keys) ha]
    simp

theorem mem_mapCoefficients [Zero S] [DecidableEq S] {f : R → S} {m : ℕ}
    (h : m ∈ p.mapCoefficients f) : m ∈ p := by
  rw [TreeMap.mem_iff_isSome_getElem?, getElem?_mapCoefficients] at h
  rw [TreeMap.mem_iff_isSome_getElem?]
  cases hopt : p[m]? <;> simp_all

theorem getD_mapCoefficients [Zero R] [Zero S] [DecidableEq S] {f : R → S}
    (hf : f 0 = 0) (p : MultilinearPolynomial R) (m : ℕ) :
    (p.mapCoefficients f).getD m 0 = f (p.getD m 0) := by
  simp only [TreeMap.getD_eq_getD_getElem?, getElem?_mapCoefficients]
  cases p[m]? with
  | none => simpa using hf.symm
  | some a => by_cases h : f a = 0 <;> simp [h]

end Maps

theorem mask_degree_eq (m : ℕ) :
    (List.range (m.log2 + 1)).countP m.testBit = m.bitIndices.toFinset.card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Nat.mem_bitIndices, and_iff_right_iff_imp]
  intro hi
  have hlt : m < 2 ^ (m.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (b := 2) (by decide) m
  by_contra! hc
  have hf := Nat.testBit_eq_false_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by decide) hc))
  simp [hi] at hf

theorem mask_degree_or_le (x y : ℕ) :
    (x ||| y).bitIndices.toFinset.card ≤ x.bitIndices.toFinset.card + y.bitIndices.toFinset.card := by
  have he : (x ||| y).bitIndices.toFinset = x.bitIndices.toFinset ∪ y.bitIndices.toFinset := by
    ext i
    simp
  rw [he]
  exact Finset.card_union_le _ _

theorem bounded_iff {R : Type} {p : MultilinearPolynomial R} {b d : ℕ} :
    p.Bounded b d ↔ ∀ m ∈ p, m < 2 ^ b ∧ m.bitIndices.toFinset.card ≤ d := by
  simp only [MultilinearPolynomial.Bounded, TreeMap.mem_keys, mask_degree_eq]

theorem bounded_empty {R : Type} (b d : ℕ) : (∅ : MultilinearPolynomial R).Bounded b d :=
  bounded_iff.mpr fun _ h => (TreeMap.not_mem_emptyc h).elim

theorem bounded_mono {R : Type} {p : MultilinearPolynomial R} {b d e : ℕ}
    (hp : p.Bounded b d) (h : d ≤ e) : p.Bounded b e :=
  bounded_iff.mpr fun k hk => (bounded_iff.mp hp k hk).imp_right (·.trans h)

theorem bounded_addTerm {R : Type} [Zero R] [Add R] [DecidableEq R]
    {p : MultilinearPolynomial R} {reduce : R → R} {b d k : ℕ} {a : R}
    (hp : p.Bounded b d) (hk : k < 2 ^ b) (hd : k.bitIndices.toFinset.card ≤ d) :
    (p.addTerm reduce k a).Bounded b d := by
  apply bounded_iff.mpr
  intro m hm
  rcases mem_addTerm hm with rfl | hm
  · exact ⟨hk, hd⟩
  · exact bounded_iff.mp hp _ hm

theorem bounded_mapCoefficients {R S : Type} [Zero S] [DecidableEq S]
    {p : MultilinearPolynomial R} {f : R → S} {b d : ℕ} (hp : p.Bounded b d) :
    (p.mapCoefficients f).Bounded b d :=
  bounded_iff.mpr fun m hm => bounded_iff.mp hp m (mem_mapCoefficients hm)

theorem foldl_preserves {A B : Type*} (l : List A) (f : B → A → B) {P : B → Prop}
    (start : B) (hstart : P start) (hf : ∀ a ∈ l, ∀ x, P x → P (f x a)) :
    P (l.foldl f start) := by
  induction l generalizing start with
  | nil => exact hstart
  | cons a l ih =>
    exact ih _ (hf a List.mem_cons_self _ hstart) (fun x hx => hf x (List.mem_cons_of_mem a hx))

theorem bounded_add {R : Type} [Zero R] [Add R] [DecidableEq R] {p q : MultilinearPolynomial R}
    {reduce : R → R} {b d : ℕ} (hp : p.Bounded b d) (hq : q.Bounded b d) :
    (p.add reduce q).Bounded b d := by
  rw [MultilinearPolynomial.add, TreeMap.foldl_eq_foldl_toList]
  apply foldl_preserves (P := fun x : MultilinearPolynomial R => x.Bounded b d) _ _ _ hp
  intro ⟨k, a⟩ hk _ h
  obtain ⟨h₁, h₂⟩ := bounded_iff.mp hq k (mem_of_toList hk)
  exact bounded_addTerm h h₁ h₂

theorem bounded_mul {R : Type} [Zero R] [Add R] [Mul R] [DecidableEq R]
    {p q : MultilinearPolynomial R} {reduce : R → R} {b d e : ℕ}
    (hp : p.Bounded b d) (hq : q.Bounded b e) : (p.mul reduce q).Bounded b (d + e) := by
  rw [MultilinearPolynomial.mul, TreeMap.foldl_eq_foldl_toList]
  apply foldl_preserves (P := fun x : MultilinearPolynomial R => x.Bounded b (d + e))
    _ _ _ (bounded_empty b (d + e))
  intro ⟨I, a⟩ hI start hs
  rw [TreeMap.foldl_eq_foldl_toList]
  apply foldl_preserves (P := fun x : MultilinearPolynomial R => x.Bounded b (d + e)) _ _ _ hs
  intro ⟨K, c⟩ hK _ h
  obtain ⟨h₁, h₂⟩ := bounded_iff.mp hp I (mem_of_toList hI)
  obtain ⟨h₃, h₄⟩ := bounded_iff.mp hq K (mem_of_toList hK)
  exact bounded_addTerm h (Nat.or_lt_two_pow h₁ h₃)
    ((mask_degree_or_le _ _).trans (Nat.add_le_add h₂ h₄))

theorem bounded_addConstant {R : Type} [Zero R] [Add R] [DecidableEq R]
    {p : MultilinearPolynomial R} {reduce : R → R} {b d : ℕ} (hp : p.Bounded b d)
    (a : R) : (p.addTerm reduce 0 a).Bounded b d :=
  bounded_addTerm hp (Nat.two_pow_pos _) (by simp)

theorem bounded_oneTerm {R : Type} [Zero R] [Add R] [DecidableEq R]
    {p : MultilinearPolynomial R} {reduce : R → R} {b : ℕ} (hp : p.Bounded b 1)
    (i : Fin b) (a : R) : (p.addTerm reduce (2 ^ i.val) a).Bounded b 1 :=
  bounded_addTerm hp (Nat.pow_lt_pow_right (by decide) i.isLt) (by simp)

end LevelledHE.Lib.GRead

end
