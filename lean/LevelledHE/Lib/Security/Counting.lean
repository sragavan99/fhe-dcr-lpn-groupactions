module

public import LevelledHE.Lib.Security.Capped
import CslibFrontier.Crypto.Negligible.Dyadic
import LevelledHE.Lib.Reductions.Decay
import LevelledHE.Lib.Params.Growth
import Mathlib.Data.Finset.Max

/-!
# Counting changes along a chain

A polynomial number of changes is controlled by one selected change per security parameter.
The selection can depend on the advised test. No bound uniform over all tests is needed.
-/

/-! Adapted from the first version’s `Lib/Secure/Counting.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib Cslib.Crypto Cslib.Probability Filter Turing.MultiTapeTM
open scoped NNReal BigOperators

private theorem advantage_le_mul_of_step_le (games : ℕ → Game) (m : ℕ) (ε : ℝ≥0)
    (h : ∀ k < m, Game.advantage (games k) (games (k + 1)) ≤ ε) :
    Game.advantage (games 0) (games m) ≤ (m : ℝ≥0) * ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hl := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    calc
      Game.advantage (games 0) (games (m + 1)) ≤
          Game.advantage (games 0) (games m) + Game.advantage (games m) (games (m + 1)) :=
        Game.advantage_triangle _ _ _
      _ ≤ (m : ℝ≥0) * ε + ε := add_le_add hl (h m (Nat.lt_succ_self _))
      _ = (↑(m + 1) : ℝ≥0) * ε := by push_cast; rw [add_mul, one_mul]

/-- Nonuniform hybrid counting with one selected position per parameter. -/
theorem indistinguishable_of_selected_steps
    (height : ℕ → ℕ) (hpos : ∀ n, 0 < height n) (hpoly : PolynomiallyBounded height)
    (H : ℕ → ℕ → PMF (List Bool))
    (hstep : ∀ idx : ℕ → ℕ, (∀ n, idx n < height n) →
      NonuniformlyIndistinguishable (fun n => H n (idx n)) (fun n => H n (idx n + 1))) :
    NonuniformlyIndistinguishable (fun n => H n 0) (fun n => H n (height n)) := by
  classical
  intro advice hAdvice D hD
  let games n k := distinguishingGame (H n k) fun word => D ((n, advice n), word)
  let gap n k := Game.advantage (games n k) (games n (k + 1))
  have hmax n : ∃ k, k < height n ∧ ∀ j < height n, gap n j ≤ gap n k := by
    obtain ⟨k, hk, hm⟩ := (Finset.range (height n)).exists_max_image (gap n)
      ⟨0, Finset.mem_range.mpr (hpos n)⟩
    exact ⟨k, Finset.mem_range.mp hk, fun j hj => hm j (Finset.mem_range.mpr hj)⟩
  choose idx hidx hbound using hmax
  have hsel : Negligible (fun n => gap n (idx n)) := hstep idx hidx advice hAdvice D hD
  apply negligible_of_le (hsel.mul_polynomiallyBounded hpoly)
  intro n
  change Game.advantage (games n 0) (games n (height n)) ≤ gap n (idx n) * height n
  rw [mul_comm]
  exact advantage_le_mul_of_step_le (games n) (height n) (gap n (idx n)) (hbound n)

/-- Combining the bounds for the two types of selected step. -/
theorem negligible_of_negligible_restrictions (p : ℕ → Bool) (err : ℕ → ℝ≥0)
    (h₁ : Negligible (fun n => if p n then err n else 0))
    (h₂ : Negligible (fun n => if p n then 0 else err n)) :
    Negligible err := by
  refine (h₁.add h₂).congr fun n => ?_
  cases hp : p n <;> simp [hp]

/-- Indistinguishability is preserved if both ensembles agree eventually with
the original ensembles. -/
theorem indistinguishable_of_eventually_eq
    {X₀ X₁ Y₀ Y₁ : ℕ → PMF (List Bool)} (h : NonuniformlyIndistinguishable X₀ X₁)
    (h₀ : X₀ =ᶠ[atTop] Y₀) (h₁ : X₁ =ᶠ[atTop] Y₁) :
    NonuniformlyIndistinguishable Y₀ Y₁ := by
  intro advice hAdvice D hD
  refine negligible_of_eventually_le (h advice hAdvice D hD) ?_
  filter_upwards [h₀, h₁] with n h₀n h₁n
  rw [h₀n, h₁n]

/-- The DCR hybrid error is negligible under the parameter exponent comparison. -/
theorem negligible_paillier_step
    (hAsymptotics : Statements.lem_param_asymptotics)
    (S : LevelledSetup) {εD δ εL : ℝ} (ht : IsTemplate εD δ εL S.alpha S.theta S.delta') :
    Negligible (fun n => Real.toNNReal ((2 : ℝ) ^ (-dcrExponent εD (S.prm n).t))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ :=
    hAsymptotics εD δ εL S.alpha S.theta S.delta' ht
  apply Lib.Reductions.negligible_rpow_neg_of_eventually_mul_logb_le (by norm_num)
  intro M
  filter_upwards [h.eventually_ge_atTop (max M 0), Lib.Params.logLam_bounds,
    Lib.Params.tendsto_logSize.eventually_ge_atTop 0] with n hn hv hlog
  have hv0 : (0 : ℝ) < logLam n := by
    exact_mod_cast zero_lt_one.trans_le (Lib.Params.one_le_logLam n)
  calc
    M * Real.logb 2 (n : ℝ) ≤ max M 0 * Real.logb 2 (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlog
    _ ≤ max M 0 * logLam n := mul_le_mul_of_nonneg_left hv.1 (le_max_right _ _)
    _ ≤ dcrExponent εD (S.prm n).t := (le_div_iff₀ hv0).mp hn

end LevelledHE.Lib.Security

end
