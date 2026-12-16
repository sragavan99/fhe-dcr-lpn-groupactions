module

public import LevelledHE.Lib.GRead.MultilinearSupport

@[expose] public section

namespace LevelledHE.Lib.GInfra

open LevelledHE.G LevelledHE.Lib.GRead

/-- A TreeMap fold sum can be taken over any finite superset of the stored keys when the
summand vanishes for a zero coefficient. -/
theorem toList_sum_eq_sum_getD {R A : Type} [Zero R] [AddCommMonoid A]
    (p : MultilinearPolynomial R) (summand : ℕ → R → A) (zero : ∀ k, summand k 0 = 0)
    (keys : Finset ℕ) (cover : p.keys.toFinset ⊆ keys) :
    (p.toList.map fun x => summand x.1 x.2).sum = ∑ k ∈ keys, summand k (p.getD k 0) := by
  classical
  calc
    _ = (p.keys.map fun k => summand k (p.getD k 0)).sum := by
      rw [← Std.TreeMap.map_fst_toList_eq_keys, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      rw [Function.comp_apply, getD_of_mem_toList (p := p) (fallback := 0) (show (a.1, a.2) ∈ p.toList from ha)]
    _ = ∑ k ∈ p.keys.toFinset, summand k (p.getD k 0) :=
      (List.sum_toFinset _ Std.TreeMap.nodup_keys).symm
    _ = _ := Finset.sum_subset cover fun k _ h => by
      rw [Std.TreeMap.getD_eq_fallback (by simpa only [List.mem_toFinset, Std.TreeMap.mem_keys] using h)]
      exact zero k

private theorem foldl_addTerm_hom {R A : Type} [AddCommMonoid R] [DecidableEq R] [AddCommMonoid A]
    (f : R →+ A) (reduce : R → R) (hreduce : ∀ a, f (reduce a) = f a)
    (entries : List (ℕ × R)) (p : MultilinearPolynomial R) (mask : ℕ) :
    f ((entries.foldl (fun acc (k, a) => acc.addTerm reduce k a) p).getD mask 0) =
      f (p.getD mask 0) + (entries.map (fun (k, a) => if k = mask then f a else 0)).sum := by
  classical
  induction entries generalizing p with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨k, a⟩ := head
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, getD_addTerm]
    by_cases h : k = mask <;> simp [h, hreduce, add_assoc]

/-- Coefficients of a reduced sum, after applying a homomorphism which ignores the reduction. -/
theorem add_coefficient_hom {R A : Type} [AddCommMonoid R] [DecidableEq R] [AddCommMonoid A]
    (f : R →+ A) (reduce : R → R) (hreduce : ∀ a, f (reduce a) = f a)
    (p q : MultilinearPolynomial R) (mask : ℕ) :
    f ((p.add reduce q).getD mask 0) = f (p.getD mask 0) + f (q.getD mask 0) := by
  classical
  rw [MultilinearPolynomial.add, Std.TreeMap.foldl_eq_foldl_toList, foldl_addTerm_hom f reduce hreduce]
  congr 1
  rw [toList_sum_eq_sum_getD q (fun k a => if k = mask then f a else 0) (by simp) q.keys.toFinset
    (Finset.Subset.refl _)]
  by_cases h : mask ∈ q.keys.toFinset
  · rw [Finset.sum_eq_single mask]
    · simp
    · intro k _ hk
      simp [hk]
    · exact fun hn => (hn h).elim
  · rw [Finset.sum_eq_zero fun k hk => ite_eq_right (show k ≠ mask by rintro rfl; exact h hk)]
    rw [Std.TreeMap.getD_eq_fallback (by simpa only [List.mem_toFinset, Std.TreeMap.mem_keys] using h), map_zero]

private theorem mul_row_coefficient_hom {R A : Type} [Semiring R] [DecidableEq R] [Semiring A]
    (f : R →+* A) (reduce : R → R) (hreduce : ∀ a, f (reduce a) = f a)
    (q p : MultilinearPolynomial R) (k : ℕ) (a : R) (mask : ℕ) :
    f ((q.foldl (fun acc j b => acc.addTerm reduce (k ||| j) (a * b)) p).getD mask 0) =
      f (p.getD mask 0) +
        (q.toList.map fun x => if (k ||| x.1) = mask then f a * f x.2 else 0).sum := by
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  have h := foldl_addTerm_hom f.toAddMonoidHom reduce hreduce
    (q.toList.map fun x => (k ||| x.1, a * x.2)) p mask
  simpa [List.foldl_map, List.map_map, Function.comp_def] using h

private theorem mul_rows_coefficient_hom {R A : Type} [Semiring R] [DecidableEq R] [Semiring A]
    (f : R →+* A) (reduce : R → R) (hreduce : ∀ a, f (reduce a) = f a)
    (rows : List (ℕ × R)) (q p : MultilinearPolynomial R) (mask : ℕ) :
    f ((rows.foldl (fun acc (k, a) =>
      q.foldl (fun sum j b => sum.addTerm reduce (k ||| j) (a * b)) acc) p).getD mask 0) =
      f (p.getD mask 0) +
        (rows.map fun row =>
          (q.toList.map fun x => if (row.1 ||| x.1) = mask then f row.2 * f x.2 else 0).sum).sum := by
  induction rows generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨k, a⟩ := x
    simp only [List.foldl_cons, ih, mul_row_coefficient_hom f reduce hreduce, List.map_cons,
      List.sum_cons, add_assoc]

/-- After applying the coefficient homomorphism, multiplication takes the usual convolution
over pairs of masks, using bitwise union for the reduced square-free product. -/
theorem mul_coefficient_hom {R A : Type} [Semiring R] [DecidableEq R] [Semiring A]
    (f : R →+* A) (reduce : R → R) (hreduce : ∀ a, f (reduce a) = f a)
    (p q : MultilinearPolynomial R) (mask : ℕ) (left right : Finset ℕ)
    (hl : p.keys.toFinset ⊆ left) (hr : q.keys.toFinset ⊆ right) :
    f ((p.mul reduce q).getD mask 0) =
      ∑ i ∈ left, ∑ j ∈ right,
        if i ||| j = mask then f (p.getD i 0) * f (q.getD j 0) else 0 := by
  classical
  rw [MultilinearPolynomial.mul, Std.TreeMap.foldl_eq_foldl_toList, mul_rows_coefficient_hom f reduce hreduce]
  simp only [Std.TreeMap.getD_emptyc, map_zero, zero_add]
  rw [toList_sum_eq_sum_getD p
    (fun i a => (q.toList.map fun x => if (i ||| x.1) = mask then f a * f x.2 else 0).sum)
    (fun _ => by simp) left hl]
  apply Finset.sum_congr rfl
  intro i _
  exact toList_sum_eq_sum_getD q (fun j b => if i ||| j = mask then f (p.getD i 0) * f b else 0)
    (fun _ => by simp) right hr

end LevelledHE.Lib.GInfra
end
