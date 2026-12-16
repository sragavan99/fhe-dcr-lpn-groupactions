module

public import LevelledHE.Lib.Efficiency.SizeBounds
import LevelledHE.Sanity.Params

/-! The order, alignment and numerical bounds of the transition parameter rows. -/

/-! Adapted from the first version’s `Lib/EfficiencyAlt/KeyGenTransitionPrimeData.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.TransitionParamsAlt

open Cslib Turing.MultiTapeTM

set_option maxRecDepth 3000

theorem rList_prm_eq (S : LevelledSetup) (lam : ℕ) :
    rList (S.tp lam) = (S.prm lam).Rlist := by
  change (S.prm lam).Rlist.toFinset.sort (· ≤ ·) = (S.prm lam).Rlist
  exact (Sanity.Params.lists_sorted S.alpha S.theta S.delta' lam).2.sortedLT.sort_toFinset

private theorem tauExp_le (S : LevelledSetup) (lam r : ℕ) (hr : 3 ≤ r) :
    tauExp (S.prm lam) r ≤ ⌈(S.delta' : ℝ)⌉₊ * (S.prm lam).n r := by
  let n := (S.prm lam).n r
  let C := ⌈(S.delta' : ℝ)⌉₊
  let A := (r : ℝ) / ((r : ℝ) - 1)
  have hn : 1 ≤ (n : ℝ) := by
    exact_mod_cast (Sanity.Params.n_pos S.alpha S.theta S.delta' lam r)
  have hA : 1 ≤ A := by
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    exact (le_div_iff₀ (by linarith : 0 < (r : ℝ) - 1)).mpr (by linarith)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl : Real.logb 2 n ≤ n := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hn0, Real.rpow_natCast]
    exact_mod_cast (Nat.lt_pow_self (a := 2) (n := n) (by decide)).le
  have hl0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn
  have hδ : (S.delta' : ℝ) ≤ C := Nat.le_ceil _
  have hmul : (S.delta' : ℝ) * Real.logb 2 n ≤ (C : ℝ) * n :=
    (mul_le_mul_of_nonneg_right hδ hl0).trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hlog : -((C * n : ℕ) : ℝ) ≤ Real.logb 2 (A * (n : ℝ) ^ (-(S.delta' : ℝ))) := by
    rw [Real.logb_mul (by linarith : A ≠ 0) (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos hn0, Nat.cast_mul]
    have hlogA := Real.logb_nonneg (b := (2 : ℝ)) (by norm_num) hA
    linarith
  have hτ : (S.prm lam).tau r =
      (2 : ℝ) ^ ⌈Real.logb 2 (A * (n : ℝ) ^ (-(S.delta' : ℝ)))⌉ :=
    Sanity.Params.tau_eq S.alpha S.theta S.delta' lam r
  have hlogτ : Int.log 2 ((2 : ℝ) ^ ⌈Real.logb 2 (A * (n : ℝ) ^ (-(S.delta' : ℝ)))⌉) =
      ⌈Real.logb 2 (A * (n : ℝ) ^ (-(S.delta' : ℝ)))⌉ := by
    simpa only [Nat.cast_ofNat] using Int.log_zpow (R := ℝ) (b := 2) (by decide) _
  unfold tauExp
  rw [hτ, hlogτ, Int.toNat_le, neg_le]
  exact_mod_cast hlog.trans (Int.le_ceil _)

abbrev TransitionPrime := ℕ × ℕ × ℕ

/-- The modulus, mask width, and number of noise-branch bits, each in unary. -/
abbrev encTransitionPrime : TransitionPrime ↪ List Bool :=
  encProd encUnary (encProd encUnary encUnary)

/-- Lookup an aligned row of the genuine parameter table. -/
def transitionPrimeAt (P : ParamTable) (i : ℕ) : TransitionPrime :=
  (P.Rlist.getD i 0, P.d.getD i 0, (-(P.tauLog.getD i 0)).toNat)

/-- The transition prime parameters in the order used by KeyGen. -/
def transitionPrimes (P : ParamTable) : List TransitionPrime :=
  (List.range P.Rlist.length).map (transitionPrimeAt P)

theorem transitionTable_Rlist (S : LevelledSetup) (lam : ℕ) :
    (S.paramTable lam).Rlist = (S.prm lam).Rlist := by
  unfold LevelledSetup.paramTable
  dsimp only

private theorem transitionTable_d (S : LevelledSetup) (lam : ℕ) :
    (S.paramTable lam).d = (S.paramTable lam).Rlist.map (S.prm lam).d := by
  unfold LevelledSetup.paramTable
  dsimp only

private theorem transitionTable_tauLog (S : LevelledSetup) (lam : ℕ) :
    (S.paramTable lam).tauLog = (S.paramTable lam).Rlist.map fun r => Int.log 2 ((S.prm lam).tau r) := by
  unfold LevelledSetup.paramTable
  dsimp only

private theorem transitionPrimeAt_eq_some {P : ParamTable} {d : ℕ → ℕ} {logτ : ℕ → ℤ}
    {i r : ℕ} (hd : P.d = P.Rlist.map d) (hl : P.tauLog = P.Rlist.map logτ)
    (hr : P.Rlist[i]? = some r) :
    transitionPrimeAt P i = (r, d r, (-(logτ r)).toNat) := by
  simp only [transitionPrimeAt, hd, hl, List.getD_eq_getElem?_getD, List.getElem?_map, hr,
    Option.map_some, Option.getD_some]

private theorem transitionPrimeAt_eq_none {P : ParamTable} {d : ℕ → ℕ} {logτ : ℕ → ℤ}
    {i : ℕ} (hd : P.d = P.Rlist.map d) (hl : P.tauLog = P.Rlist.map logτ)
    (hr : P.Rlist[i]? = none) :
    transitionPrimeAt P i = (0, 0, 0) := by
  simp only [transitionPrimeAt, hd, hl, List.getD_eq_getElem?_getD, List.getElem?_map, hr,
    Option.map_none, Option.getD_none, neg_zero, Int.toNat_zero]

private theorem transitionPrimeAt_eq (S : LevelledSetup) (lam i : ℕ)
    (hi : i < (S.prm lam).Rlist.length) :
    transitionPrimeAt (S.paramTable lam) i =
      ((S.prm lam).Rlist.get ⟨i, hi⟩, (S.prm lam).d ((S.prm lam).Rlist.get ⟨i, hi⟩),
        tauExp (S.prm lam) ((S.prm lam).Rlist.get ⟨i, hi⟩)) := by
  have hr : (S.paramTable lam).Rlist[i]? = some ((S.prm lam).Rlist.get ⟨i, hi⟩) := by
    rw [transitionTable_Rlist]
    exact List.getElem?_eq_getElem hi
  have he := transitionPrimeAt_eq_some (transitionTable_d S lam) (transitionTable_tauLog S lam) hr
  simpa only [tauExp] using he

private theorem map_range_eq_map_of_pointwise {α β : Type} (l : List α) (f : ℕ → β) (g : α → β)
    (h : ∀ i (hi : i < l.length), f i = g (l.get ⟨i, hi⟩)) :
    (List.range l.length).map f = l.map g := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro i _ hj
    simp only [List.getElem_map, List.getElem_range]
    exact h i (by simpa only [List.length_map] using hj)

theorem transitionPrimes_eq (S : LevelledSetup) (lam : ℕ) :
    transitionPrimes (S.paramTable lam) = (rList (S.tp lam)).map fun r =>
      (r, (S.prm lam).d r, tauExp (S.prm lam) r) := by
  unfold transitionPrimes
  rw [rList_prm_eq, transitionTable_Rlist]
  exact map_range_eq_map_of_pointwise _ _ _ (transitionPrimeAt_eq S lam)

theorem transitionPrimeAt_bounds (S : LevelledSetup) (lam i : ℕ) :
    (transitionPrimeAt (S.paramTable lam) i).1 ≤ 2 * (S.prm lam).y' ∧
    (transitionPrimeAt (S.paramTable lam) i).2.1 ≤
      4 * ((S.prm lam).nstar + (S.prm lam).Rlist.length) + 1 ∧
    (transitionPrimeAt (S.paramTable lam) i).2.2 ≤
      ⌈(S.delta' : ℝ)⌉₊ * ((S.prm lam).nstar + (S.prm lam).Rlist.length) := by
  cases h : (S.paramTable lam).Rlist[i]? with
  | none =>
    have he := transitionPrimeAt_eq_none (transitionTable_d S lam) (transitionTable_tauLog S lam) h
    rw [he]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | some r =>
    have hr := List.mem_of_getElem? h
    rw [transitionTable_Rlist] at hr
    have he := transitionPrimeAt_eq_some (transitionTable_d S lam) (transitionTable_tauLog S lam) h
    rw [he]
    have hn : (S.prm lam).n r ≤ (S.prm lam).nstar + (S.prm lam).Rlist.length :=
      Nat.add_le_add_left List.idxOf_le_length _
    have hr3 : 3 ≤ r := by
      rw [LevelledSetup.prm, Sanity.Params.Rlist_eq] at hr
      have hsub := (Sanity.Params.takeUntilProductExceeds_prefix _ _).subset hr
      exact (List.mem_range'_1.mp (List.mem_of_mem_filter hsub)).1
    have hk := (tauExp_le S lam r hr3).trans (Nat.mul_le_mul_left ⌈(S.delta' : ℝ)⌉₊ hn)
    exact ⟨(Sanity.Params.Rlist_lt_two_y' S.alpha S.theta S.delta' lam r hr).le,
      Efficiency.d_le _ _, hk⟩

end LevelledHE.Lib.TransitionParamsAlt

end
