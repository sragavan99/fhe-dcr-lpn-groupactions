module

public import LevelledHE.Statements.lem_hoeffding
public import LevelledHE.Statements.lem_residue_poly
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import LevelledHE.Sanity.Transition
import Mathlib.Tactic.Linarith

/-! The active coordinates and the tail bound for a lifted read. -/

@[expose] public section

namespace LevelledHE.Lib.IntervalFailure

open Cslib.Probability
open scoped Matrix

private def activeVars {π : TransitionParams} (f : Mask π) (r : ℕ) : Finset (Var π) :=
  Finset.univ.filter fun v => v.r = r ∧ truePoint f v = true

private theorem mem_activeVars {π : TransitionParams} {f : Mask π} {r : ℕ} {v : Var π} :
    v ∈ activeVars f r ↔ v.r = r ∧ truePoint f v = true := by
  simp only [activeVars, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The active variable at a given coordinate specifies the corresponding mask entry. -/
private theorem mask_at_eq {π : TransitionParams} {f : Mask π} {v : Var π} {r : ℕ}
    (hr : v.r = r) (hz : truePoint f v = true) :
    f r ⟨v.j, hr ▸ v.j_lt⟩ = (v.a : ZMod r) := by
  subst r
  exact of_decide_eq_true hz

private theorem activeVars_card_le_weight {π : TransitionParams} (f : Mask π) (r : ℕ) :
    (activeVars f r).card ≤ weight (f r) := by
  classical
  let idx (v : activeVars f r) : Fin (π.d r) :=
    ⟨v.1.j, lt_of_lt_of_eq v.1.j_lt (congrArg π.d (mem_activeVars.mp v.2).1)⟩
  have hval (v : activeVars f r) : (f r (idx v)).val = v.1.a := by
    rw [mask_at_eq (mem_activeVars.mp v.2).1 (mem_activeVars.mp v.2).2]
    exact ZMod.val_natCast_of_lt
      (lt_of_lt_of_eq (TransitionParams.mem_varSet.mp v.1.2).2.2.2 (mem_activeVars.mp v.2).1)
  let j (v : activeVars f r) : ↥(Finset.univ.filter fun i => f r i ≠ 0) :=
    ⟨idx v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => by
      have ha : 0 < v.1.a := (TransitionParams.mem_varSet.mp v.1.2).2.2.1
      have hv := hval v
      rw [he, ZMod.val_zero] at hv
      exact (Nat.ne_of_gt ha) hv.symm⟩⟩
  have hinj : Function.Injective j := by
    intro v v' he
    have hi : idx v = idx v' := congrArg Subtype.val he
    have hj : v.1.j = v'.1.j := congrArg Fin.val hi
    have ha : v.1.a = v'.1.a := by rw [← hval v, ← hval v', hi]
    have hr : v.1.r = v'.1.r :=
      (mem_activeVars.mp v.2).1.trans (mem_activeVars.mp v'.2).1.symm
    exact Subtype.ext (Subtype.ext (Prod.ext hr (Prod.ext hj ha)))
  have hc := Fintype.card_le_of_injective j hinj
  simpa only [Fintype.card_coe, weight] using hc

private theorem boolEval_liftedRead_active {π : TransitionParams} (f : Mask π)
    (pub : TransitionPublic π) (r : ℕ) (ω : Fin (4 * π.t) → ZMod r) (u : ReadCoins π r) :
    boolEval (truePoint f) (liftedRead pub r ω u) = (ω ⬝ᵥ pub.y r).valMinAbs +
      ∑ v : activeVars f r, liftCoeff r (kappa pub r ω v.1 (mem_activeVars.mp v.2).1) (u v.1) := by
  rw [Sanity.Transition.boolEval_liftedRead]
  congr 1
  let F (v : Var π) : ℤ :=
    if hr : v.r = r then liftCoeff r (kappa pub r ω v hr) (u v) else 0
  calc
    _ = ∑ v ∈ activeVars f r, F v := by
      rw [activeVars, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hr : v.r = r <;> by_cases hv : truePoint f v = true <;> simp [F, hr, hv]
    _ = ∑ v : activeVars f r, F v := (Finset.sum_coe_sort _ F).symm
    _ = _ := Finset.sum_congr rfl fun v _ => dite_eq_left (mem_activeVars.mp v.2).1

/-- With the query fixed and the tape uniform, a lifted read exits its interval with at most
the two-sided Hoeffding tail for its at most `w_r` active terms. -/
theorem fixed_read_failure_le
    (hH : Statements.lem_hoeffding) (hR : Statements.lem_residue_poly)
    {π : TransitionParams} (hπ : π.Admissible) {key : TransitionKey π} (hk : key.Valid)
    (r : ℕ) (hr : r ∈ π.R) (ω : Fin (4 * π.t) → ZMod r) :
    ((PMF.uniformOfFintype (ReadCoins π r)).toOuterMeasure
        {u | ¬ IntervalEvent key r (liftedRead key.pub r ω u)}).toReal ≤
      readFailureBound π r := by
  classical
  unfold readFailureBound
  set Δ : ℝ := (π.W r : ℝ) - ((r : ℝ) - 1) / 2
  have hrpos : 0 < r := (hπ.oddPrime_R r hr).1.pos
  let : NeZero r := ⟨hrpos.ne'⟩
  have hrr : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hrmax : max r 1 = r := max_eq_left hrpos
  have hodd := (hπ.oddPrime_R r hr).1.mod_two_eq_one_iff_ne_two.mpr (hπ.oddPrime_R r hr).2
  have hhalf : ((r / 2 : ℕ) : ℝ) = ((r : ℝ) - 1) / 2 := by
    have hn : 2 * (r / 2) + 1 = r := by omega
    have hnR : 2 * ((r / 2 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hn
    linarith
  have hWge : ((r : ℝ) - 1) / 2 ≤ π.W r := by
    rw [← hhalf]
    have h := hπ.W_ge r hr
    exact_mod_cast (show r / 2 ≤ π.W r by omega)
  let A := activeVars key.mask r
  let Z (a : A) (u : Fin (max r 1)) : ℝ :=
    (liftCoeff r (kappa key.pub r ω a.1 (mem_activeVars.mp a.2).1) u : ℤ)
  let c : ℝ := (ω ⬝ᵥ key.pub.y r).valMinAbs
  have hc : |c| ≤ ((r : ℝ) - 1) / 2 := by
    dsimp only [c]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← hhalf]
    exact_mod_cast ZMod.natAbs_valMinAbs_le (ω ⬝ᵥ key.pub.y r)
  have hreal (u : ReadCoins π r) :
      ((boolEval (truePoint key.mask) (liftedRead key.pub r ω u) : ℤ) : ℝ) =
        c + ∑ a : A, Z a (u a.1) := by
    rw [boolEval_liftedRead_active, Int.cast_add, Int.cast_sum]
  by_cases hW : Δ = 0
  · have he : -2 * Δ ^ 2 / ((π.w r : ℝ) * (r : ℝ) ^ 2) = 0 := by
      simp only [hW, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div]
    rw [he, Real.exp_zero, mul_one]
    exact (ENNReal.toReal_mono (by simp)
      (PMF.toOuterMeasure_le_one (PMF.uniformOfFintype (ReadCoins π r)) _)).trans (by norm_num)
  by_cases hm : Fintype.card A = 0
  · let : IsEmpty A := Fintype.card_eq_zero_iff.mp hm
    have hA (u : ReadCoins π r) : IntervalEvent key r (liftedRead key.pub r ω u) := by
      have hu : |((boolEval (truePoint key.mask) (liftedRead key.pub r ω u) : ℤ) : ℝ)| ≤
          (π.W r : ℝ) := by
        rw [hreal, show (Finset.univ : Finset A) = ∅ from Subsingleton.elim _ _,
          Finset.sum_empty, add_zero]
        exact hc.trans hWge
      unfold IntervalEvent
      exact_mod_cast hu
    have he : {u | ¬ IntervalEvent key r (liftedRead key.pub r ω u)} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun u hu => hu (hA u)
    rw [he, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  have hd : 0 < Δ := lt_of_le_of_ne (sub_nonneg.mpr hWge) (Ne.symm hW)
  have hmpos : 1 ≤ Fintype.card A := Nat.one_le_iff_ne_zero.mpr hm
  let p (_a : A) := PMF.uniformOfFintype (Fin (max r 1))
  have hbounds : ∀ a : A, ∃ l : ℝ, ∀ u ∈ (p a).support, l ≤ Z a u ∧ Z a u ≤ l + r := by
    intro a
    let κ := kappa key.pub r ω a.1 (mem_activeVars.mp a.2).1
    refine ⟨(κ : ℝ) - r, fun u _ => ?_⟩
    have hu : (u : ℕ) < r := lt_of_lt_of_eq u.isLt hrmax
    have hs := ((hR π hπ key hk r hr ω 0 hrpos).1 a.1 (mem_activeVars.mp a.2).1 u hu).1
    change liftCoeff r κ u = (κ : ℤ) - r ∨ liftCoeff r κ u = κ at hs
    change (κ : ℝ) - r ≤ ((liftCoeff r κ u : ℤ) : ℝ) ∧
      ((liftCoeff r κ u : ℤ) : ℝ) ≤ (κ : ℝ) - r + r
    rcases hs with h | h
    · rw [h, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      exact ⟨le_rfl, le_add_of_nonneg_right hrr.le⟩
    · rw [h, Int.cast_natCast, sub_add_cancel]
      exact ⟨sub_le_self _ hrr.le, le_rfl⟩
  have hmean : ∑ u : A → Fin (max r 1), (PMF.pi p u).toReal * ∑ a : A, Z a (u a) = 0 := by
    rw [PMF.sum_pi_mul_sum p Z]
    apply Finset.sum_eq_zero
    intro a _
    simp only [p, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [← Finset.mul_sum]
    have hz : ∑ u : Fin (max r 1), Z a u = 0 := by
      dsimp only [Z]
      rw [← Int.cast_sum, Fin.sum_univ_eq_sum_range, hrmax,
        (hR π hπ key hk r hr ω 0 hrpos).2.1 a.1 (mem_activeVars.mp a.2).1, Int.cast_zero]
    rw [hz, mul_zero]
  let T : Set (A → Fin (max r 1)) := {u | Δ ≤ |∑ a : A, Z a (u a)|}
  have htail := (hH.1 A (fun _ => Fin (max r 1)) p Z r hmpos hrr hbounds Δ hd).2
  simp only [hmean, sub_zero] at htail
  have hsub :
      {u | ¬ IntervalEvent key r (liftedRead key.pub r ω u)} ⊆ A.restrict ⁻¹' T := by
    intro u hu
    change Δ ≤ |∑ a : A, Z a (u a.1)|
    have hfail : (π.W r : ℝ) <
        |((boolEval (truePoint key.mask) (liftedRead key.pub r ω u) : ℤ) : ℝ)| := by
      have hu' : (π.W r : ℤ) < |boolEval (truePoint key.mask) (liftedRead key.pub r ω u)| :=
        lt_of_not_ge hu
      exact_mod_cast hu'
    rw [hreal] at hfail
    have habs := abs_add_le c (∑ a : A, Z a (u a.1))
    dsimp only [Δ]
    linarith only [hc, hfail, habs]
  have hcard : Fintype.card A ≤ π.w r := by
    rw [Fintype.card_coe]
    exact (activeVars_card_le_weight key.mask r).trans (hk.weight_le r hr)
  have hcards : (Fintype.card A : ℝ) ≤ π.w r := by exact_mod_cast hcard
  have hden : 0 < (Fintype.card A : ℝ) * (r : ℝ) ^ 2 := by
    exact mul_pos (by exact_mod_cast hmpos) (pow_pos hrr _)
  calc
    _ ≤ ((PMF.uniformOfFintype (ReadCoins π r)).toOuterMeasure (A.restrict ⁻¹' T)).toReal :=
      ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ((PMF.uniformOfFintype (ReadCoins π r)).toOuterMeasure.mono hsub)
    _ = ((PMF.pi p).toOuterMeasure T).toReal := by
      rw [← _root_.PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_pi_map_restrict]
      rw [PMF.pi_uniformOfFintype]
    _ ≤ 2 * Real.exp (-(2 * Δ ^ 2) / (Fintype.card A * (r : ℝ) ^ 2)) := htail
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hden
        (mul_le_mul_of_nonneg_right hcards (sq_nonneg (r : ℝ)))

end LevelledHE.Lib.IntervalFailure

end
