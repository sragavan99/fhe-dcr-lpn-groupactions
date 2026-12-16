module

public import LevelledHE.Statements.lem_lane_votes_generic
public import LevelledHE.Proofs.lem_hoeffding
public import LevelledHE.Lib.Lanes.BundleLaw

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib.Probability Cslib.Circuits LevelledHE.LaneVotes
open scoped BigOperators

private def failureScore (b : Bool) : ℝ := if b then 0 else 1

/-- An upper tail for the number of failures of independent Boolean indicators. -/
private theorem indicator_failure_tail {n : ℕ} (hn : 0 < n) (q : Fin n → PMF Bool)
    {p a : ℝ} (hmean : ∀ i, (q i false).toReal ≤ p) (ha : p < a) :
    Pr[PMF.pi q, {bits | (n : ℝ) * a ≤ ∑ i, failureScore (bits i)}] ≤
      Real.exp (-2 * (n : ℝ) * (a - p) ^ 2) := by
  let score (bits : Fin n → Bool) := ∑ i, failureScore (bits i)
  let mean := ∑ bits, (PMF.pi q bits).toReal * score bits
  let Δ : ℝ := n * (a - p)
  have hm : mean ≤ n * p := by
    dsimp only [mean, score]
    rw [PMF.sum_pi_mul_sum q (fun _ => failureScore)]
    simp only [Fintype.sum_bool, failureScore, Bool.false_eq_true, ite_true, ite_false,
      mul_zero, mul_one, zero_add]
    calc
      (∑ i, (q i false).toReal) ≤ ∑ _ : Fin n, p := Finset.sum_le_sum fun i _ => hmean i
      _ = n * p := by simp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hΔ : 0 < Δ := mul_pos hn' (sub_pos.mpr ha)
  have hscore (i : Fin n) : ∃ b : ℝ, ∀ x ∈ (q i).support,
      b ≤ failureScore x ∧ failureScore x ≤ b + 1 := by
    exact ⟨0, fun x _ => by cases x <;> norm_num [failureScore]⟩
  have h := (lem_hoeffding.1 (Fin n) (fun _ => Bool) q (fun _ => failureScore) 1
    (by simpa only [Fintype.card_fin] using (Nat.succ_le_of_lt hn)) (by norm_num) hscore Δ hΔ).1
  change Pr[PMF.pi q, {bits | Δ ≤ score bits - mean}] ≤
    Real.exp (-(2 * Δ ^ 2) / ((Fintype.card (Fin n) : ℝ) * (1 : ℝ) ^ 2)) at h
  rw [Fintype.card_fin, one_pow, mul_one] at h
  have hexp : -(2 * Δ ^ 2) / (n : ℝ) = -2 * (n : ℝ) * (a - p) ^ 2 := by
    dsimp only [Δ]
    field_simp [hn'.ne']
  rw [hexp] at h
  refine (PMF.toOuterMeasure_toReal_mono _ ?_).trans h
  intro bits hbits
  change (n : ℝ) * a ≤ score bits at hbits
  change Δ ≤ score bits - mean
  dsimp only [Δ]
  linarith only [hm, hbits]

private theorem probability_false_eq_compl {Ω : Type} (μ : PMF Ω) (f : Ω → Bool) :
    ((μ.map f) false).toReal + Pr[μ, {x | f x = true}] = 1 := by
  rw [← _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_map_apply]
  have h := PMF.toOuterMeasure_toReal_add_compl μ (f ⁻¹' {false})
  have he : (f ⁻¹' ({false} : Set Bool))ᶜ = {x | f x = true} := by
    ext x
    cases hx : f x <;> simp [hx]
  rw [he] at h
  exact h

open Classical in
/-- Both conditional lane-count tails in prelims.tex, using the joint indicator law. -/
theorem conditional_vote_tails {Ω Lane : Type} {n : ℕ} (hn : 0 < n)
    (conditional : PMF Ω) (lanes : Ω → Fin n → Lane) (correct : Lane → Bool → Prop)
    (b : Bool) {a p : ℝ} (ha : 1 / 2 < a) (hp : p < 1 - a)
    (hproduct :
      let indicators := conditional.map fun run i => decide (correct (lanes run i) b)
      indicators = PMF.pi (fun i => indicators.map fun bits => bits i))
    (hsuccess : ∀ i : Fin n, 1 - p ≤ Pr[conditional, {run | correct (lanes run i) b}]) :
    Pr[conditional, {run | ¬ IsGood a correct b (List.ofFn (lanes run))}] ≤
        Real.exp (-2 * (n : ℝ) * (1 - a - p) ^ 2) ∧
      Pr[conditional, {run | 2 * correctCount correct b (List.ofFn (lanes run)) ≤ n}] ≤
        Real.exp (-2 * (n : ℝ) * (1 / 2 - p) ^ 2) := by
  let vote (run : Ω) (i : Fin n) : Bool := decide (correct (lanes run i) b)
  let indicators := conditional.map vote
  let q (i : Fin n) : PMF Bool := indicators.map fun bits => bits i
  have hq (i : Fin n) : (q i false).toReal ≤ p := by
    have hsum := probability_false_eq_compl conditional (fun run => vote run i)
    have he : {x : Ω | vote x i = true} = {x | correct (lanes x i) b} := by
      ext run
      simp only [vote, Set.mem_ofPred_eq, decide_eq_true_eq]
    rw [he] at hsum
    have hmass : q i = conditional.map (fun run => vote run i) :=
      _root_.PMF.map_comp _ _ _
    rw [← hmass] at hsum
    linarith only [hsum, hsuccess i]
  have hcount (run : Ω) :
      (correctCount correct b (List.ofFn (lanes run)) : ℝ) +
        (∑ i, failureScore (vote run i)) = n := by
    rw [correctCount, cast_length_filter_ofFn, ← Finset.sum_add_distrib]
    have hi (i : Fin n) :
        (if decide (correct (lanes run i) b) then (1 : ℝ) else 0) +
          failureScore (vote run i) = 1 := by
      simp only [vote, failureScore]
      split <;> norm_num [*]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have htail {s : ℝ} (hs : p < s) :
      Pr[conditional, {run | (n : ℝ) * s ≤ ∑ i, failureScore (vote run i)}] ≤
        Real.exp (-2 * (n : ℝ) * (s - p) ^ 2) := by
    have he : {run : Ω | (n : ℝ) * s ≤ ∑ i, failureScore (vote run i)} =
        vote ⁻¹' {bits | (n : ℝ) * s ≤ ∑ i, failureScore (bits i)} := rfl
    rw [he, ← _root_.PMF.toOuterMeasure_map_apply]
    change Pr[indicators, _] ≤ _
    have hEq : indicators = PMF.pi q := hproduct
    rw [hEq]
    exact indicator_failure_tail hn q hq hs
  constructor
  · refine (PMF.toOuterMeasure_toReal_mono conditional ?_).trans (htail hp)
    intro run hrun
    have hbad := lt_of_not_ge hrun
    change (correctCount correct b (List.ofFn (lanes run)) : ℝ) <
      a * ((List.ofFn (lanes run)).length : ℝ) at hbad
    rw [List.length_ofFn] at hbad
    have eq := hcount run
    change (n : ℝ) * (1 - a) ≤ _
    linarith only [hbad, eq]
  · have hp' : p < 1 / 2 := by linarith only [hp, ha]
    refine (PMF.toOuterMeasure_toReal_mono conditional ?_).trans (htail hp')
    intro run hrun
    have hgood : 2 * (correctCount correct b (List.ofFn (lanes run)) : ℝ) ≤ n := by
      exact_mod_cast (show 2 * correctCount correct b (List.ofFn (lanes run)) ≤ n from hrun)
    have eq := hcount run
    change (n : ℝ) * (1 / 2) ≤ _
    linarith only [hgood, eq]

end LevelledHE.Lib.Lanes

end
