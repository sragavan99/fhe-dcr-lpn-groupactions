module

public import LevelledHE.Lib.GTransition.Turns
public import Mathlib.Algebra.Order.Round

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2

private theorem distToInt_le_winding (x : ℝ) (n : ℤ) : distToInt x ≤ |x - n| := round_le x n

private theorem distToInt_add (x y : ℝ) : distToInt (x + y) ≤ distToInt x + distToInt y := by
  calc
    _ ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| := distToInt_le_winding _ _
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by rw [Int.cast_add]; ring_nf
    _ ≤ _ := abs_add_le _ _

private theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  have h (x : ℝ) : distToInt (-x) ≤ distToInt x := by
    calc
      _ ≤ |-x - ((-round x : ℤ) : ℝ)| := distToInt_le_winding _ (-round x)
      _ = _ := by rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]; rfl
  exact le_antisymm (h x) (by simpa using h (-x))

private theorem distToInt_sub (x y : ℝ) : distToInt (x - y) ≤ distToInt x + distToInt y := by
  simpa only [sub_eq_add_neg, distToInt_neg] using distToInt_add x (-y)

private theorem cast_rationalTurnDistance (q : ℚ) : (rationalTurnDistance q : ℝ) = distToInt (q : ℝ) := by
  have hround : roundDown q = -round (-(q : ℝ)) := by
    rw [roundDown, round_eq, ← Rat.ceil_cast (α := ℝ)]
    push_cast
    rw [show (q : ℝ) - 1 / 2 = -(-(q : ℝ) + 1 / 2) by ring, Int.ceil_neg]
  rw [rationalTurnDistance, Rat.cast_abs, Rat.cast_sub, Rat.cast_intCast, hround, Int.cast_neg,
    ← distToInt_neg (q : ℝ), distToInt]
  rw [show (q : ℝ) - -(round (-(q : ℝ)) : ℝ) = -(-(q : ℝ) - (round (-(q : ℝ)) : ℝ)) by ring, abs_neg]

private theorem dist_lt_sixth_of_cos_gt_half (x : ℝ)
    (h : 1 / 2 < Real.cos (2 * Real.pi * x)) : distToInt x < 1 / 6 := by
  let θ := 2 * Real.pi * (x - (round x : ℝ))
  have hangle : 2 * Real.pi * x = θ + (round x : ℝ) * (2 * Real.pi) := by dsimp [θ]; ring
  rw [hangle, Real.cos_add_int_mul_two_pi] at h
  have hpos : 0 ≤ (2 * Real.pi : ℝ) := by positivity
  have absθ : |θ| = 2 * Real.pi * distToInt x := by
    change |2 * Real.pi * (x - (round x : ℝ))| = _
    rw [abs_mul, abs_of_nonneg hpos, distToInt]
  have hub : |θ| ≤ Real.pi := by
    rw [absθ]
    have hdist : distToInt x ≤ 1 / 2 := abs_sub_round x
    nlinarith only [mul_le_mul_of_nonneg_left hdist hpos]
  have h₀ : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  have h₁ : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hb : |θ| < Real.pi / 3 := by
    by_contra! hn
    have hc := Real.strictAntiOn_cos.antitoneOn ⟨h₀, h₁⟩ ⟨abs_nonneg _, hub⟩ hn
    rw [Real.cos_abs, Real.cos_pi_div_three] at hc
    exact (not_lt_of_ge hc) h
  rw [absθ] at hb
  have ht : Real.pi / 3 = (2 * Real.pi) * (1 / 6) := by ring
  rw [ht] at hb
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * Real.pi)).mp hb

private def axisMax (best next : ℚ × ℚ) : ℚ × ℚ := if best.2 < next.2 then next else best

private theorem axisMax_mem_max (xs : List (ℚ × ℚ)) (start : ℚ × ℚ) :
    xs.foldl axisMax start ∈ start :: xs ∧
      ∀ q ∈ start :: xs, q.2 ≤ (xs.foldl axisMax start).2 := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨hm, hMax⟩ := ih (axisMax start x)
    by_cases hs : start.2 < x.2
    · simp only [axisMax, hs, ite_true] at hm hMax ⊢
      refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hs.le.trans (hMax _ (List.mem_cons_self ..))
      · exact hMax _ hq
    · simp only [axisMax, hs, ite_false] at hm hMax ⊢
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp hm with hm | hm
        · exact List.mem_cons.mpr (Or.inl hm)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hMax _ (List.mem_cons_self ..)
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (le_of_not_gt hs).trans (hMax _ (List.mem_cons_self ..))
        · exact hMax _ (List.mem_cons_of_mem _ hq)

private theorem signed_component_large (θ : ℝ) :
    (2 : ℝ) / 3 < Real.cos θ ∨ 2 / 3 < Real.sin θ ∨
      2 / 3 < -Real.cos θ ∨ 2 / 3 < -Real.sin θ := by
  by_contra! h
  obtain ⟨hc, hs, hnc, hns⟩ := h
  have hc2 := mul_nonneg (show 0 ≤ 2 / 3 - Real.cos θ by linarith only [hc])
    (show 0 ≤ 2 / 3 + Real.cos θ by linarith only [hnc])
  have hs2 := mul_nonneg (show 0 ≤ 2 / 3 - Real.sin θ by linarith only [hs])
    (show 0 ≤ 2 / 3 + Real.sin θ by linarith only [hns])
  nlinarith only [Real.sin_sq_add_cos_sq θ, hc2, hs2]

/-- The chosen quarter-turn axis is within a sixth of a turn of the true phase. -/
theorem trialAxis_distance (φ : ℝ) (c s : ℚ)
    (hc : |(c : ℝ) - Real.cos (2 * Real.pi * φ)| < 1 / 32)
    (hs : |(s : ℝ) - Real.sin (2 * Real.pi * φ)| < 1 / 32) :
    distToInt ((trialAxis c s : ℝ) - φ) < 1 / 6 := by
  let later : List (ℚ × ℚ) := [(1 / 4, s), (1 / 2, -c), (3 / 4, -s)]
  let choices : List (ℚ × ℚ) := (0, c) :: later
  let best := later.foldl axisMax (0, c)
  have hbest : best ∈ choices ∧ ∀ q ∈ choices, q.2 ≤ best.2 := axisMax_mem_max later (0, c)
  let θ := 2 * Real.pi * φ
  have hScore (q : ℚ × ℚ) (hq : q ∈ choices) :
      |(q.2 : ℝ) - Real.cos (2 * Real.pi * (φ - q.1))| < 1 / 32 := by
    simp only [choices, later, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · simpa only [Rat.cast_zero, sub_zero] using hc
    · have hangle : 2 * Real.pi * (φ - ((1 / 4 : ℚ) : ℝ)) = θ - Real.pi / 2 := by
        norm_num [θ]; ring
      simpa only [hangle, Real.cos_sub_pi_div_two] using hs
    · have hangle : 2 * Real.pi * (φ - ((1 / 2 : ℚ) : ℝ)) = θ - Real.pi := by
        norm_num [θ]; ring
      simpa only [hangle, Rat.cast_neg, Real.cos_sub_pi, neg_sub_neg, abs_sub_comm (Real.cos θ)] using hc
    · have hangle : 2 * Real.pi * (φ - ((3 / 4 : ℚ) : ℝ)) = (θ - Real.pi / 2) - Real.pi := by
        norm_num [θ]; ring
      simpa only [hangle, Rat.cast_neg, Real.cos_sub_pi, Real.cos_sub_pi_div_two, neg_sub_neg, abs_sub_comm (Real.sin θ)] using hs
  have hMax (q : ℚ × ℚ) (hq : q ∈ choices) : (q.2 : ℝ) ≤ best.2 := by
    exact_mod_cast hbest.2 q hq
  have big : (2 : ℝ) / 3 - 1 / 32 < (best.2 : ℝ) := by
    have h₀ := hMax (0, c) (by simp [choices])
    have h₁ := hMax (1 / 4, s) (by simp [choices, later])
    have h₂ : -(c : ℝ) ≤ best.2 := by
      simpa only [Rat.cast_neg] using (hMax (1 / 2, -c) (by simp [choices, later]))
    have h₃ : -(s : ℝ) ≤ best.2 := by
      simpa only [Rat.cast_neg] using (hMax (3 / 4, -s) (by simp [choices, later]))
    have hc' := abs_lt.mp hc
    have hs' := abs_lt.mp hs
    rcases signed_component_large θ with h | h | h | h <;>
      dsimp only [θ] at h <;> linarith only [h, h₀, h₁, h₂, h₃, hc'.1, hc'.2, hs'.1, hs'.2]
  have hp := abs_lt.mp (hScore best hbest.1)
  have hl : 1 / 2 < Real.cos (2 * Real.pi * (φ - (best.1 : ℝ))) := by linarith only [hp.2, big]
  have ha : (trialAxis c s : ℝ) - φ = -(φ - (best.1 : ℝ)) := by
    change (best.1 : ℝ) - φ = _
    ring
  rw [ha, distToInt_neg]
  exact dist_lt_sixth_of_cos_gt_half _ hl

private def chooseHalf (next axis : ℚ) : ℚ :=
  let first := next / 2
  let second := first + 1 / 2
  if rationalTurnDistance (first - axis) ≤ rationalTurnDistance (second - axis) then first else second

private theorem distToInt_half : distToInt (1 / 2) = 1 / 2 := by
  unfold distToInt
  have hr : round (1 / 2 : ℝ) = 1 := by simpa only [one_div] using (round_two_inv (α := ℝ))
  rw [hr]
  norm_num

private theorem half_candidates (x y φ : ℝ) (k : ℤ) (hk : 2 * φ = y + (k : ℝ)) :
    distToInt (x / 2 - φ) ≤ distToInt (x - y) / 2 ∨
      distToInt (x / 2 + 1 / 2 - φ) ≤ distToInt (x - y) / 2 := by
  let signed := x - y - (round (x - y) : ℝ)
  let winding := round (x - y) - k
  let q := winding / 2
  have hpar := Int.emod_add_mul_ediv winding 2
  have hsum : x - y - (k : ℝ) = signed + (winding : ℝ) := by
    dsimp only [signed, winding]
    push_cast
    ring
  have habs : |signed / 2| = distToInt (x - y) / 2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rfl
  rcases Int.emod_two_eq_zero_or_one winding with he | ho
  · have hq : (winding : ℝ) = 2 * (q : ℝ) := by
      rw [he, zero_add] at hpar
      exact_mod_cast hpar.symm
    left
    have heq : x / 2 - φ - (q : ℝ) = signed / 2 := by linarith only [hk, hsum, hq]
    exact (distToInt_le_winding _ q).trans (by rw [heq, habs])
  · have hq : (winding : ℝ) = 1 + 2 * (q : ℝ) := by
      rw [ho] at hpar
      exact_mod_cast hpar.symm
    right
    have heq : x / 2 + 1 / 2 - φ - ((q + 1 : ℤ) : ℝ) = signed / 2 := by
      push_cast
      linarith only [hk, hsum, hq]
    exact (distToInt_le_winding _ (q + 1)).trans (by rw [heq, habs])

private theorem chooseHalf_distance (next axis : ℚ) (φ doubled δ : ℝ) (k : ℤ)
    (hd : 2 * φ = doubled + (k : ℝ))
    (hnext : distToInt ((next : ℝ) - doubled) < δ) (hδ : δ ≤ 1 / 6)
    (haxis : distToInt ((axis : ℝ) - φ) < 1 / 6) :
    distToInt ((chooseHalf next axis : ℝ) - φ) < δ / 2 := by
  let first : ℚ := next / 2
  let second : ℚ := first + 1 / 2
  have hfirst : (first : ℝ) = (next : ℝ) / 2 := by norm_num [first]
  have hsecond : (second : ℝ) = (next : ℝ) / 2 + 1 / 2 := by norm_num [second, hfirst]
  have hclose : distToInt ((first : ℝ) - φ) ≤ distToInt ((next : ℝ) - doubled) / 2 ∨
      distToInt ((second : ℝ) - φ) ≤ distToInt ((next : ℝ) - doubled) / 2 := by
    simpa only [hfirst, hsecond] using half_candidates (next : ℝ) doubled φ k hd
  have hAxis (candidate : ℚ) (hc : distToInt ((candidate : ℝ) - φ) ≤ distToInt ((next : ℝ) - doubled) / 2) :
      distToInt ((candidate : ℝ) - axis) < 1 / 4 := by
    have h₀ : (candidate : ℝ) - axis = ((candidate : ℝ) - φ) - ((axis : ℝ) - φ) := by ring
    rw [h₀]
    linarith only [distToInt_sub ((candidate : ℝ) - φ) ((axis : ℝ) - φ), hc, haxis, hnext, hδ]
  have hApart : 1 / 2 ≤ distToInt ((second : ℝ) - axis) + distToInt ((first : ℝ) - axis) := by
    have hEq : ((second : ℝ) - axis) - ((first : ℝ) - axis) = 1 / 2 := by rw [hfirst, hsecond]; ring
    simpa only [hEq, distToInt_half] using
      (distToInt_sub ((second : ℝ) - axis) ((first : ℝ) - axis))
  have horder : rationalTurnDistance (first - axis) ≤ rationalTurnDistance (second - axis) ↔
      distToInt ((first : ℝ) - axis) ≤ distToInt ((second : ℝ) - axis) := by
    rw [← Rat.cast_le (K := ℝ), cast_rationalTurnDistance, cast_rationalTurnDistance, Rat.cast_sub, Rat.cast_sub]
  change distToInt (((if rationalTurnDistance (first - axis) ≤ rationalTurnDistance (second - axis)
    then first else second : ℚ) : ℝ) - φ) < _
  rcases hclose with hc | hc
  · have haq := hAxis first hc
    have hchoose := horder.mpr (show distToInt ((first : ℝ) - axis) ≤ distToInt ((second : ℝ) - axis) by
      linarith only [haq, hApart])
    simp only [hchoose, ite_true]
    linarith only [hc, hnext]
  · have haq := hAxis second hc
    have hchoose : ¬rationalTurnDistance (first - axis) ≤ rationalTurnDistance (second - axis) := by
      intro h
      have hh := horder.mp h
      linarith only [haq, hApart, hh]
    simp only [hchoose, ite_false]
    linarith only [hc, hnext]

private theorem labelTurns_doubling {order : ℕ} [NeZero order] (label : ZMod order) (i : ℕ) :
    ∃ winding : ℤ, 2 * labelTurns label i = labelTurns label (i + 1) + winding := by
  apply (coe_turn_eq_iff _ _).mp
  rw [two_mul, AddCircle.coe_add]
  let x : ZMod order := (2 : ZMod order) ^ i * label
  change turnsHom order x + turnsHom order x = turnsHom order ((2 : ZMod order) ^ (i + 1) * label)
  rw [← map_add, ← two_mul, pow_succ', mul_assoc]

private theorem unwind_distance (axes : ℕ → ℚ) (trueTurns : ℕ → ℝ) (n : ℕ)
    (haxis : ∀ i < n, distToInt ((axes i : ℝ) - trueTurns i) < 1 / 6)
    (hdouble : ∀ i < n, ∃ winding : ℤ, 2 * trueTurns i = trueTurns (i + 1) + winding)
    (start : ℚ) (δ : ℝ) (hδ : δ ≤ 1 / 6) (hstart : distToInt ((start : ℝ) - trueTurns n) < δ) :
    distToInt ((((List.finRange n).reverse).foldl (fun q i => chooseHalf q (axes i.val)) start : ℚ) -
      trueTurns 0) < δ / (2 : ℝ) ^ n := by
  induction n generalizing start δ with
  | zero => simpa using hstart
  | succ n ih =>
    rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ← List.map_reverse, List.foldl_map]
    obtain ⟨k, hk⟩ := hdouble n (Nat.lt_succ_self _)
    have hhalf := chooseHalf_distance start (axes n) (trueTurns n) (trueTurns (n + 1)) δ k hk
      hstart hδ (haxis n (Nat.lt_succ_self _))
    have hh := ih (fun i hi => haxis i (Nat.lt_succ_of_lt hi)) (fun i hi => hdouble i (Nat.lt_succ_of_lt hi))
      (chooseHalf start (axes n)) (δ / 2) (by linarith only [hδ]) hhalf
    simpa only [Fin.val_castSucc, Fin.val_last, pow_succ, div_div, mul_comm (2 : ℝ) ((2 : ℝ) ^ n)] using hh

private theorem roundDown_of_abs_lt_half (x : ℚ) (z : ℤ) (h : |(x : ℝ) - z| < 1 / 2) : roundDown x = z := by
  rw [roundDown, ← Rat.ceil_cast (α := ℝ), Rat.cast_sub]
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  apply Int.ceil_eq_iff.mpr
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  constructor <;> linarith only [hlo, hhi]

/-- The reconstruction halves the angular error per doubling and rounds to the same residue. -/
theorem estimateLabel_of_score_bounds (b order : ℕ) [NeZero order] (horder : order < 2 ^ b)
    (label : ZMod order) (means : Fin (b + 1) → ℚ × ℚ)
    (hscores : ∀ i : Fin (b + 1),
      |((means i).1 : ℝ) - Real.cos (2 * Real.pi * labelTurns label i.val)| < 1 / 32 ∧
      |((means i).2 : ℝ) - Real.sin (2 * Real.pi * labelTurns label i.val)| < 1 / 32) :
    estimateLabel b order means = label := by
  let axes (i : ℕ) : ℚ := if hi : i < b + 1 then trialAxis (means ⟨i, hi⟩).1 (means ⟨i, hi⟩).2 else 0
  have haxis (i : ℕ) (hi : i < b + 1) : distToInt ((axes i : ℝ) - labelTurns label i) < 1 / 6 := by
    simp only [axes, dite_eq_left hi]
    exact trialAxis_distance _ _ _ (hscores ⟨i, hi⟩).1 (hscores ⟨i, hi⟩).2
  have unwind := unwind_distance axes (labelTurns label) b
    (fun i hi => haxis i (Nat.lt_succ_of_lt hi)) (fun i _ => labelTurns_doubling label i)
    (axes b) (1 / 6) le_rfl (haxis b (Nat.lt_succ_self _))
  have est : estimateTurns b means = (List.finRange b).reverse.foldl (fun q i => chooseHalf q (axes i.val)) (axes b) := by
    dsimp only [estimateTurns]
    congr 1
    · funext next i
      have hi : i.val < b + 1 := Nat.lt_succ_of_lt i.isLt
      simp only [axes, dite_eq_left hi, chooseHalf]
      rfl
    · simp only [axes, dite_eq_left (Nat.lt_succ_self b)]
      rfl
  rw [← est] at unwind
  have hval : labelTurns label 0 = (label.val : ℝ) / order := by simp [labelTurns, groupTurns]
  rw [hval] at unwind
  let x := estimateTurns b means
  let winding := round ((x : ℝ) - (label.val : ℝ) / order)
  let z : ℤ := (label.val : ℤ) + (order : ℤ) * winding
  have ho : (0 : ℝ) < order := by exact_mod_cast NeZero.pos order
  have hB : (order : ℝ) < (2 : ℝ) ^ b := by exact_mod_cast horder
  have hscaled : |(((order : ℚ) * x : ℚ) : ℝ) - (z : ℝ)| < 1 / 2 := by
    have heq : (((order : ℚ) * x : ℚ) : ℝ) - (z : ℝ) = (order : ℝ) *
        ((x : ℝ) - (label.val : ℝ) / order - (winding : ℝ)) := by
      simp only [Rat.cast_mul, Rat.cast_natCast, z, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      field_simp
      ring
    rw [heq, abs_mul, abs_of_nonneg ho.le]
    change (order : ℝ) * distToInt ((x : ℝ) - (label.val : ℝ) / order) < 1 / 2
    have h₁ := mul_lt_mul_of_pos_right unwind (by positivity : 0 < (2 : ℝ) ^ b)
    rw [div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ b ≠ 0)] at h₁
    have hnonneg : 0 ≤ distToInt ((x : ℝ) - (label.val : ℝ) / order) := abs_nonneg _
    have h₂ := mul_le_mul_of_nonneg_right hB.le hnonneg
    linarith only [h₁, h₂]
  change (roundDown ((order : ℚ) * x) : ZMod order) = label
  rw [roundDown_of_abs_lt_half _ z hscaled]
  simp [z, ZMod.natCast_val, ZMod.cast_id]

end LevelledHE.Lib.GTransition

end
