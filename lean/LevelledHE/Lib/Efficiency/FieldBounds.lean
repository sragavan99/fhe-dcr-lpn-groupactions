module

public import LevelledHE.Lib.Efficiency.SizeBounds
import LevelledHE.Sanity.Params

/-! Polynomial size of the checksum range and number of fields used by the scheme. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib

theorem polynomiallyBounded_y (S : LevelledSetup) :
    PolynomiallyBounded (fun lam => (S.prm lam).y) := by
  let c := PolynomiallyBounded.const
  have ht := polynomiallyBounded_t S
  apply ((c 2).mul (((c 4096).mul (ht.pow 2)).add (c 1))).mono_of_le
  intro lam
  exact two_pow_clog_le (4096 * (S.prm lam).t ^ 2)

theorem polynomiallyBounded_T (S : LevelledSetup) :
    PolynomiallyBounded (fun lam => (S.prm lam).T) := by
  let c := PolynomiallyBounded.const
  have ht := polynomiallyBounded_t S
  have hy := polynomiallyBounded_y S
  apply (((c 4).mul ht).mul ((c 2).mul hy)).mono_of_le
  intro lam
  change 4 * (S.prm lam).t * (2 * (S.prm lam).y - 2) ≤ _
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private theorem prefixLengthBound {B a : ℕ} {xs : List ℕ} (ha : 1 ≤ a)
    (hxs : ∀ x ∈ xs, 2 ≤ x) :
    (takeUntilProductExceeds.go B a xs).length ≤ B + 1 - a := by
  induction xs generalizing a with
  | nil => simp [takeUntilProductExceeds.go]
  | cons x xs ih =>
      by_cases h : B < a
      · simp [takeUntilProductExceeds.go, h]
      · have hx := hxs x List.mem_cons_self
        have hm : a + 1 ≤ a * x := by
          have hh := Nat.mul_le_mul_left a hx
          omega
        have hh := ih (ha.trans (Nat.le_succ _ |>.trans hm))
          (fun y hy => hxs y (List.mem_cons_of_mem x hy))
        simp only [takeUntilProductExceeds.go, h, ite_false, List.length_cons]
        omega

theorem length_Rlist_le (S : LevelledSetup) (lam : ℕ) :
    (S.prm lam).Rlist.length ≤ (S.prm lam).T := by
  rw [LevelledSetup.prm, Sanity.Params.Rlist_eq, takeUntilProductExceeds]
  let p := params S.alpha S.theta S.delta' lam
  let xs := (List.range' 3 (2 * p.y' - 3)).filter fun r => r.Prime ∧ r ≠ 2
  have hxs (x : ℕ) (hx : x ∈ xs) : 2 ≤ x := by
    have hp : x.Prime ∧ x ≠ 2 := of_decide_eq_true (List.mem_filter.mp hx).2
    exact hp.1.two_le
  have h := prefixLengthBound (B := p.T) (a := 1) (Nat.le_refl _) hxs
  simpa only [Nat.add_sub_cancel] using h

theorem polynomiallyBounded_Rlist_length (S : LevelledSetup) :
    PolynomiallyBounded (fun lam => (S.prm lam).Rlist.length) :=
  (polynomiallyBounded_T S).mono_of_le (length_Rlist_le S)

end LevelledHE.Lib.Efficiency

end
