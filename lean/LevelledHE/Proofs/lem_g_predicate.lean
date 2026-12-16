module

public import LevelledHE.Statements.lem_g_predicate
public import LevelledHE.Lib.GRead.PredicateLift

@[expose] public section

namespace LevelledHE

open G Lib.GRead
open Std (TreeMap)

private def divideIntCoefficients (n : ℕ) : ℤ →+ ℚ where
  toFun a := (a : ℚ) / n
  map_zero' := by simp
  map_add' a b := by simp [add_div]

private theorem eval_divideIntCoefficients (n : ℕ) (p : MultilinearPolynomial ℤ) (actor : ℕ) :
    (p.mapCoefficients (fun a : ℤ => (a : ℚ) / n)).eval actor = (p.eval actor : ℚ) / n :=
  eval_mapCoefficients (divideIntCoefficients n) p actor

private theorem roundDown_zero : roundDown 0 = 0 := by
  norm_num [roundDown, Int.ceil_eq_iff]

private theorem abs_roundDown_sub (q : ℚ) : |(roundDown q : ℝ) - (q : ℝ)| ≤ 1 / 2 := by
  have hlo := (Rat.cast_le_intCast (K := ℝ)).mpr (Int.le_ceil (q - 1 / 2))
  have hhi := (Rat.intCast_lt_cast (K := ℝ)).mpr (Int.ceil_lt_add_one (q - 1 / 2))
  push_cast at hlo hhi
  rw [roundDown, abs_le]
  constructor <;> linarith only [hlo, hhi]

private theorem rounded_eval_error (n : ℕ) (p : MultilinearPolynomial ℚ) (actor count : ℕ)
    (hcount : p.size ≤ count) :
    |((p.mapCoefficients (fun a => roundDown ((n : ℚ) * a))).eval actor : ℝ) -
      (n : ℝ) * (p.eval actor : ℝ)| ≤ (count : ℝ) / 2 := by
  let f := fun a : ℚ => roundDown ((n : ℚ) * a)
  have hf : f 0 = 0 := by simp [f, roundDown_zero]
  change |((p.mapCoefficients f).eval actor : ℝ) - (n : ℝ) * (p.eval actor : ℝ)| ≤ _
  have hsubset : (p.mapCoefficients f).keys.toFinset ⊆ p.keys.toFinset := by
    intro m hm
    exact List.mem_toFinset.mpr (TreeMap.mem_keys.mpr
      (mem_mapCoefficients (TreeMap.mem_keys.mp (List.mem_toFinset.mp hm))))
  rw [eval_eq_sum_of_subset _ _ hsubset, eval_eq_sum]
  push_cast [apply_ite]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    ∑ m ∈ p.keys.toFinset, |(if m &&& actor = m then ↑((p.mapCoefficients f).getD m 0) else 0) -
        (n : ℝ) * (if m &&& actor = m then ↑(p.getD m 0) else 0)| ≤
        ∑ _m ∈ p.keys.toFinset, (1 / 2 : ℝ) := by
      apply Finset.sum_le_sum
      intro m _
      rw [getD_mapCoefficients hf]
      split
      · unfold f
        have h := abs_roundDown_sub ((n : ℚ) * p.getD m 0)
        push_cast at h
        exact h
      · norm_num
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup p.nodup_keys, TreeMap.length_keys]
      have hc : (p.size : ℝ) ≤ count := by exact_mod_cast hcount
      linarith only [hc]

theorem lem_g_predicate : Statements.lem_g_predicate := by
  intro b degree count κ predicate input hp hκ hinput hcount
  let n := predicate.prime ^ κ
  let a := input.mapCoefficients (fun coefficient => roundDown ((n : ℚ) * coefficient))
  let A := amplifyPredicate κ id (predicate.fermatLift id)
  let out := (a.mul id A).mapCoefficients (fun numerator : ℤ => (numerator : ℚ) / n)
  have hn : 0 < n := Nat.pow_pos hp.pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  change out.Bounded b (degree + (2 * κ - 1) * (predicate.prime - 1)) ∧
    (∀ m, (out.getD m 0).den ∣ n) ∧ _
  refine ⟨bounded_mapCoefficients (bounded_mul (bounded_mapCoefficients hinput)
      (bounded_amplify (bounded_fermatLift predicate id))), ?_, ?_⟩
  · intro m
    rw [show out.getD m 0 = ((a.mul id A).getD m 0 : ℚ) / n from
      getD_mapCoefficients (by simp) _ _]
    exact_mod_cast (show (((((a.mul id A).getD m 0 : ℤ) : ℚ) / n).den : ℤ) ∣ (n : ℤ) by
      simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd ((a.mul id A).getD m 0) (n : ℤ))
  · intro actor _
    let β := P2.bitNat (predicate.eval actor)
    have hA := amplify_modEq κ hκ (predicate.prime : ℤ) (predicate.fermatLift id)
      actor (predicate.eval actor) (fermatLift_modEq predicate hp actor)
    obtain ⟨w, hw⟩ := hA.symm.dvd
    have hw' : A.eval actor - (β : ℤ) = (n : ℤ) * w := by
      simpa only [n, A, β, Nat.cast_pow] using hw
    have hround := rounded_eval_error n input actor count hcount
    change |(a.eval actor : ℝ) - (n : ℝ) * (input.eval actor : ℝ)| ≤ _ at hround
    rw [← Nat.cast_pow]
    change distToInt ((out.eval actor : ℝ) - (β : ℝ) * (input.eval actor : ℝ)) ≤
      (count : ℝ) / (2 * (n : ℝ))
    have he : ((out.eval actor : ℝ) - (β : ℝ) * (input.eval actor : ℝ)) -
        ((a.eval actor * w : ℤ) : ℝ) =
      (β : ℝ) * ((a.eval actor : ℝ) - (n : ℝ) * (input.eval actor : ℝ)) / n := by
      unfold out
      rw [eval_divideIntCoefficients, eval_mul]
      push_cast [apply_ite]
      have hwR : (A.eval actor : ℝ) - (β : ℝ) = (n : ℝ) * (w : ℝ) := by exact_mod_cast hw'
      field_simp
      linear_combination (a.eval actor : ℝ) * hwR
    refine (round_le _ (a.eval actor * w)).trans ?_
    rw [he, abs_div, abs_of_pos hnR, abs_mul, div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ hnR.le
    have hβ : (β : ℝ) ≤ 1 := by
      dsimp [β]
      cases predicate.eval actor <;> norm_num [P2.bitNat]
    rw [abs_of_nonneg (Nat.cast_nonneg β)]
    exact (mul_le_mul_of_nonneg_right hβ (abs_nonneg _)).trans (by simpa only [one_mul] using hround)

end LevelledHE

end
