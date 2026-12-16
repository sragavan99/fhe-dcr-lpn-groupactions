module

public import LevelledHE.Lib.GRead.MultilinearSupport
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Std

theorem foldl_add_value {A B R : Type*} [AddMonoid R] (l : List A) (f : B → A → B)
    (g : B → R) (term : A → R) (start : B)
    (h : ∀ x ∈ l, ∀ acc, g (f acc x) = g acc + term x) :
    g (l.foldl f start) = g start + (l.map term).sum := by
  induction l generalizing start with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih _ (fun y hy => h y (List.mem_cons_of_mem x hy)),
      h x List.mem_cons_self, List.map_cons, List.sum_cons, add_assoc]

theorem eval_eq_list_sum {R : Type} [AddMonoid R] (p : MultilinearPolynomial R) (actor : ℕ) :
    p.eval actor = (p.toList.map fun x => if x.1 &&& actor = x.1 then x.2 else 0).sum := by
  rw [MultilinearPolynomial.eval, TreeMap.foldl_eq_foldl_toList]
  have h := foldl_add_value p.toList
    (fun acc x => if x.1 &&& actor = x.1 then acc + x.2 else acc) id
    (fun x => if x.1 &&& actor = x.1 then x.2 else 0) 0
  simpa only [id_eq, zero_add] using h (fun x _ acc => by split <;> simp)

theorem eval_eq_sum {R : Type} [AddCommMonoid R] (p : MultilinearPolynomial R) (actor : ℕ) :
    p.eval actor = ∑ m ∈ p.keys.toFinset, if m &&& actor = m then p.getD m 0 else 0 := by
  rw [eval_eq_list_sum, List.sum_toFinset _ p.nodup_keys, ← TreeMap.map_fst_toList_eq_keys, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨m, a⟩ hm
  simp only [Function.comp_apply, getD_of_mem_toList hm]

theorem eval_eq_sum_of_subset {R : Type} [AddCommMonoid R] (p : MultilinearPolynomial R)
    (actor : ℕ) {s : Finset ℕ} (hs : p.keys.toFinset ⊆ s) :
    p.eval actor = ∑ m ∈ s, if m &&& actor = m then p.getD m 0 else 0 := by
  rw [eval_eq_sum]
  apply Finset.sum_subset hs
  intro m _ hm
  have h : m ∉ p := fun h => hm (List.mem_toFinset.mpr (TreeMap.mem_keys.mpr h))
  simp [TreeMap.getD_eq_fallback h]

@[simp] theorem eval_empty {R : Type} [AddCommMonoid R] (actor : ℕ) :
    (∅ : MultilinearPolynomial R).eval actor = 0 := by
  simp [eval_eq_sum]

theorem eval_addTerm {R : Type} [AddCommMonoid R] [DecidableEq R]
    (p : MultilinearPolynomial R) (actor k : ℕ) (a : R) :
    (p.addTerm id k a).eval actor = p.eval actor + if k &&& actor = k then a else 0 := by
  let s := insert k p.keys.toFinset
  have hp : p.keys.toFinset ⊆ s := Finset.subset_insert _ _
  have hq : (p.addTerm id k a).keys.toFinset ⊆ s := by
    intro m hm
    rcases mem_addTerm (TreeMap.mem_keys.mp (List.mem_toFinset.mp hm)) with rfl | hm
    · exact Finset.mem_insert_self _ _
    · exact hp (List.mem_toFinset.mpr (TreeMap.mem_keys.mpr hm))
  rw [eval_eq_sum_of_subset _ _ hq, eval_eq_sum_of_subset _ _ hp]
  have hmain : ∀ m ∈ s,
      (if m &&& actor = m then (p.addTerm id k a).getD m 0 else 0) =
        (if m &&& actor = m then p.getD m 0 else 0) +
        if k = m then (if k &&& actor = k then a else 0) else 0 := by
    intro m _
    rw [getD_addTerm]
    by_cases h : k = m
    · subst m
      split <;> simp_all
    · simp [h]
  rw [Finset.sum_congr rfl hmain, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp [s]

theorem eval_add {R : Type} [AddCommMonoid R] [DecidableEq R]
    (p q : MultilinearPolynomial R) (actor : ℕ) :
    (p.add id q).eval actor = p.eval actor + q.eval actor := by
  rw [MultilinearPolynomial.add, TreeMap.foldl_eq_foldl_toList, eval_eq_list_sum q]
  exact foldl_add_value _ _ (fun a => MultilinearPolynomial.eval a actor) _ _
    (fun x _ acc => eval_addTerm acc actor x.1 x.2)

theorem land_eq_self_iff (x a : ℕ) : x &&& a = x ↔ ∀ i, x.testBit i = true → a.testBit i = true := by
  constructor
  · intro h i hi
    have hh := congrArg (fun j : ℕ => j.testBit i) h
    simpa [hi] using hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases hi : x.testBit i
    · simp [hi]
    · simp [hi, h i hi]

theorem lor_land_eq_self_iff (x y a : ℕ) :
    (x ||| y) &&& a = x ||| y ↔ x &&& a = x ∧ y &&& a = y := by
  simp only [land_eq_self_iff, Nat.testBit_lor, Bool.or_eq_true, or_imp, forall_and]

theorem two_pow_land_eq_self_iff (i a : ℕ) :
    2 ^ i &&& a = 2 ^ i ↔ a.testBit i = true := by
  rw [land_eq_self_iff]
  simp [Nat.testBit_two_pow]

theorem eval_mul {R : Type} [Semiring R] [DecidableEq R]
    (p q : MultilinearPolynomial R) (actor : ℕ) :
    (p.mul id q).eval actor = p.eval actor * q.eval actor := by
  let T : ℕ × R → R := fun x => if x.1 &&& actor = x.1 then x.2 else 0
  rw [MultilinearPolynomial.mul, TreeMap.foldl_eq_foldl_toList, eval_eq_list_sum p,
    ← List.sum_map_mul_right]
  have he : ∀ x ∈ p.toList, ∀ acc : MultilinearPolynomial R,
      (q.foldl (fun acc K b => acc.addTerm id (x.1 ||| K) (x.2 * b)) acc).eval actor =
        acc.eval actor + T x * q.eval actor := by
    intro x _ acc
    rw [TreeMap.foldl_eq_foldl_toList, eval_eq_list_sum q, ← List.sum_map_mul_left]
    have h := foldl_add_value q.toList
      (fun acc y => MultilinearPolynomial.addTerm id acc (x.1 ||| y.1) (x.2 * y.2))
      (fun p => p.eval actor) (fun y => T x * T y) acc
    apply h
    intro y _ acc
    simp only [eval_addTerm, lor_land_eq_self_iff]
    by_cases hx : x.1 &&& actor = x.1 <;> by_cases hy : y.1 &&& actor = y.1 <;> simp [T, hx, hy]
  simpa only [eval_empty, zero_add, List.map_map] using
    foldl_add_value p.toList
      (fun (acc : MultilinearPolynomial R) (x : ℕ × R) => q.foldl (fun acc K b => MultilinearPolynomial.addTerm id acc (x.1 ||| K) (x.2 * b)) acc)
      (fun p => MultilinearPolynomial.eval p actor) (fun x => T x * q.eval actor) ∅ he

theorem eval_mapCoefficients {R S : Type} [AddCommMonoid R] [AddCommMonoid S]
    [DecidableEq S] (f : R →+ S) (p : MultilinearPolynomial R) (actor : ℕ) :
    (p.mapCoefficients f).eval actor = f (p.eval actor) := by
  have hsubset : (p.mapCoefficients f).keys.toFinset ⊆ p.keys.toFinset := by
    intro m hm
    exact List.mem_toFinset.mpr (TreeMap.mem_keys.mpr
      (mem_mapCoefficients (TreeMap.mem_keys.mp (List.mem_toFinset.mp hm))))
  rw [eval_eq_sum_of_subset _ _ hsubset, eval_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [getD_mapCoefficients (map_zero f)]
  split <;> simp

theorem eval_addConstant {R : Type} [AddCommMonoid R] [DecidableEq R]
    (p : MultilinearPolynomial R) (actor : ℕ) (a : R) :
    (p.addTerm id 0 a).eval actor = p.eval actor + a := by
  rw [eval_addTerm]
  simp

theorem eval_addOneTerm {R : Type} [AddCommMonoid R] [DecidableEq R]
    (p : MultilinearPolynomial R) (actor i : ℕ) (a : R) :
    (p.addTerm id (2 ^ i) a).eval actor =
      p.eval actor + if actor.testBit i then a else 0 := by
  simp only [eval_addTerm, two_pow_land_eq_self_iff]

theorem multilinear_powers_succ {R : Type} [Zero R] [One R] [Add R] [Mul R] [DecidableEq R]
    (p : MultilinearPolynomial R) (reduce : R → R) (n : ℕ) :
    p.powers reduce (n + 1) =
      (p.powers reduce n).push (MultilinearPolynomial.mul reduce
        ((p.powers reduce n)[n]?.getD ∅) p) := by
  simp only [MultilinearPolynomial.powers, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

theorem multilinear_powers_size {R : Type} [Zero R] [One R] [Add R] [Mul R] [DecidableEq R]
    (p : MultilinearPolynomial R) (reduce : R → R) (n : ℕ) :
    (p.powers reduce n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [multilinear_powers_succ, Array.size_push, ih]

theorem bounded_powers {R : Type} [Zero R] [One R] [Add R] [Mul R] [DecidableEq R]
    {p : MultilinearPolynomial R} {reduce : R → R} {b d : ℕ} (hp : p.Bounded b d)
    {i n : ℕ} (hi : i ≤ n) : ((p.powers reduce n)[i]?.getD ∅).Bounded b (i * d) := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    change ((∅ : MultilinearPolynomial R).addTerm reduce 0 1).Bounded b (0 * d)
    exact bounded_addConstant (bounded_empty _ _) _
  | succ n ih =>
    rw [multilinear_powers_succ, Array.getElem?_push, multilinear_powers_size]
    split
    next he =>
      subst i
      rw [Option.getD_some, Nat.succ_mul]
      exact bounded_mul (ih le_rfl) hp
    next he =>
      exact ih (by omega)

theorem eval_powers {R : Type} [Semiring R] [DecidableEq R] (p : MultilinearPolynomial R)
    (actor : ℕ) {i n : ℕ} (hi : i ≤ n) :
    ((p.powers id n)[i]?.getD ∅).eval actor = p.eval actor ^ i := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    change ((∅ : MultilinearPolynomial R).addTerm id 0 1).eval actor = p.eval actor ^ 0
    simp [eval_addConstant]
  | succ n ih =>
    rw [multilinear_powers_succ, Array.getElem?_push, multilinear_powers_size]
    split
    next he =>
      subst i
      rw [Option.getD_some, eval_mul, ih le_rfl, pow_succ]
    next he =>
      exact ih (by omega)

end LevelledHE.Lib.GRead

end
