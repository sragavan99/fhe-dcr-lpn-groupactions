module

public import LevelledHE.Statements.lem_hoeffding
public import LevelledHE.Defs.Levelled
public import LevelledHE.Lib.Lanes.Traversal

/-! Independent lane bundles and the Hoeffding bounds for counts of their failing lanes. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Cslib.Probability Cslib.Circuits

/-- A list of repeated calls has the independent product law, in call order. -/
theorem eval_run_repeated {α : Type} (n : ℕ) (p : DrawComp α) :
    ProbComp.eval (DrawComp.run ((List.range n).mapM fun _ => p)) =
      (PMF.iid (ProbComp.eval (DrawComp.run p)) n).map List.ofFn := by
  simp only [eval_run_eq_evalWith, ← List.map_coe_finRange_eq_range, List.mapM_map,
    evalWith_mapM_finRange, Function.comp_def, PMF.piFin_const]

/-- Repeated calls produce lists with mass given by the product of the individual masses. -/
theorem eval_run_repeated_apply {α : Type} (n : ℕ) (p : DrawComp α) (B : List α) :
    ProbComp.eval (DrawComp.run ((List.range n).mapM fun _ => p)) B =
      if B.length = n then (B.map (ProbComp.eval (DrawComp.run p))).prod else 0 := by
  simp only [eval_run_eq_evalWith, evalWith_mapM_range_const_apply]

/-- The number of lanes assigned to a positive-layer node is a positive power of two. -/
theorem laneCount_pow (S : LevelledSetup) (lam L : ℕ) {ℓ : ℕ}
    (C : Circuit nandSignature ℓ 1) (w : Wire ℓ C.size) (k : ℕ) :
    ∃ j, S.laneCount lam L C w k = 2 ^ j := by
  classical
  rw [LevelledSetup.laneCount]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The cardinality of a filtered tuple list is the sum of its indicator scores. -/
theorem cast_length_filter_ofFn {α : Type} (p : α → Bool) {n : ℕ} (v : Fin n → α) :
    (((List.ofFn v).filter p).length : ℝ) = ∑ i, if p (v i) then (1 : ℝ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    by_cases h : p (v 0)
    · simp only [List.filter_cons_of_pos h, List.length_cons, Nat.cast_succ, ite_eq_left h, ih]
      exact add_comm _ _
    · simp only [List.filter_cons_of_neg h, ite_eq_right h, ih, zero_add]

/-- The proportion of `true` entries in independent Boolean draws exceeds `a` only with the
Hoeffding probability for a positive gap between `a` and the individual mean bound `ε`. -/
theorem iid_true_tail (hoeffding : Statements.lem_hoeffding) (q : PMF Bool)
    {n : ℕ} (hn : 1 ≤ n) {ε a : ℝ} (hmean : (q true).toReal ≤ ε) (ha : ε < a) :
    Pr[PMF.iid q n, {v | (n : ℝ) * a ≤ ∑ i, if v i then (1 : ℝ) else 0}] ≤
      Real.exp (-2 * (n : ℝ) * (a - ε) ^ 2) := by
  let p : Fin n → PMF Bool := fun _ => q
  let Z : Fin n → Bool → ℝ := fun _ b => if b then 1 else 0
  let sum (v : Fin n → Bool) := ∑ i, Z i (v i)
  let mean := ∑ v, (PMF.pi p v).toReal * sum v
  let Δ : ℝ := n * (a - ε)
  have hm : mean = n * (q true).toReal := by
    dsimp only [mean, sum]
    rw [PMF.sum_pi_mul_sum p Z]
    simp only [p, Z, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, mul_zero, mul_one,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hΔ : 0 < Δ := mul_pos hn' (sub_pos.mpr ha)
  have hZ (i : Fin n) : ∃ b : ℝ, ∀ x ∈ (p i).support, b ≤ Z i x ∧ Z i x ≤ b + 1 := by
    refine ⟨0, fun x _ => ?_⟩
    cases x <;> norm_num [Z]
  have h := (hoeffding.1 (Fin n) (fun _ => Bool) p Z 1
    (by simpa only [Fintype.card_fin] using hn) (by norm_num) hZ Δ hΔ).1
  change Pr[PMF.pi p, {v | Δ ≤ sum v - mean}] ≤
    Real.exp (-(2 * Δ ^ 2) / ((Fintype.card (Fin n) : ℝ) * (1 : ℝ) ^ 2)) at h
  rw [Fintype.card_fin, one_pow, mul_one] at h
  have hexp : -(2 * Δ ^ 2) / (n : ℝ) = -2 * (n : ℝ) * (a - ε) ^ 2 := by
    dsimp only [Δ]
    field_simp [hn'.ne']
  rw [hexp] at h
  rw [← PMF.piFin_const, PMF.piFin_eq_pi]
  apply (PMF.toOuterMeasure_toReal_mono (PMF.pi p) ?_).trans h
  intro v hv
  change (n : ℝ) * a ≤ sum v at hv
  change Δ ≤ sum v - mean
  have hb := mul_le_mul_of_nonneg_left hmean hn'.le
  rw [hm]
  dsimp only [Δ]
  linarith only [hv, hb]

/-- Hoeffding bound for the number of failures in a list of independent lanes. -/
theorem iid_filter_tail {α : Type} (hoeffding : Statements.lem_hoeffding) (p : PMF α)
    (bad : α → Bool) {n : ℕ} (hn : 1 ≤ n) {ε a : ℝ}
    (hmean : Pr[p, {x | bad x}] ≤ ε) (ha : ε < a) :
    Pr[(PMF.iid p n).map List.ofFn, {B | (B.length : ℝ) * a ≤ (B.filter bad).length}] ≤
      Real.exp (-2 * (n : ℝ) * (a - ε) ^ 2) := by
  let q := p.map bad
  let E : Set (Fin n → Bool) := {v | (n : ℝ) * a ≤ ∑ i, if v i then (1 : ℝ) else 0}
  have hq : (q true).toReal ≤ ε := by
    dsimp only [q]
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact hmean
  rw [PMF.toOuterMeasure_map_apply]
  have hpre : List.ofFn ⁻¹' {B : List α | (B.length : ℝ) * a ≤ (B.filter bad).length} =
      (fun (x : Fin n → α) i => bad (x i)) ⁻¹' E := by
    ext v
    change (((List.ofFn v).length : ℝ) * a ≤ ((List.ofFn v).filter bad).length) ↔
      (n : ℝ) * a ≤ ∑ i, if bad (v i) then (1 : ℝ) else 0
    rw [List.length_ofFn, cast_length_filter_ofFn]
  rw [hpre, ← PMF.toOuterMeasure_map_apply, ← PMF.iid_map]
  exact iid_true_tail hoeffding q hn hq ha

private theorem count_true_add_count_false (bits : List Bool) :
    bits.count true + bits.count false = bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    cases b <;> simp <;> omega

/-- More than half the votes for a bit force that bit to win. -/
theorem majorityBit_eq_of_count (bits : List Bool) (b : Bool) (h : bits.length < 2 * bits.count b) :
    majorityBit bits = b := by
  cases b with
  | true => exact decide_eq_true h
  | false =>
    have hcount := count_true_add_count_false bits
    exact decide_eq_false (by omega)

/-- Enough certified votes for a bit in the input force the majority of all output votes. -/
theorem majorityBit_eq_of_filter {α : Type} (xs : List α) (vote : α → Bool) (good : α → Bool)
    (b : Bool) (hgood : ∀ x, good x → vote x = b)
    (h : xs.length < 2 * (xs.filter good).length) : majorityBit (xs.map vote) = b := by
  apply majorityBit_eq_of_count _ _
  rw [List.length_map, List.count_eq_length_filter, List.filter_map, List.length_map]
  have hmono : (xs.filter good).length ≤ (xs.filter fun x => vote x == b).length := by
    simp only [← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro x _ hx
    exact beq_iff_eq.mpr (hgood x hx)
  exact h.trans_le (Nat.mul_le_mul_left _ hmono)

private theorem coe_bundle_eq_map (N : ℕ) (B : List ℕ) :
    (B : List (ZMod (N ^ 2))) = B.map (fun (c : ℕ) => (c : ZMod (N ^ 2))) :=
  bind_pure_comp (m := List) (fun (c : ℕ) => (c : ZMod (N ^ 2))) B

/-- Reading a bundle applies the residue-level decoder to each natural-number lane. -/
theorem map_decodedBit_nat (N : ℕ) (B : List ℕ) :
    B.map (decodedBit N) = B.map (fun (c : ℕ) => decodedBit N (c : ZMod (N ^ 2))) := by
  rw [coe_bundle_eq_map, List.map_map]
  rfl

open Classical in
/-- Count the good residues directly in the natural-number bundle. -/
theorem goodBundle_iff_filter (N : ℕ) (B : List ℕ) (b : Bool) :
    GoodBundle N B b ↔ 7 * B.length ≤
      8 * (B.filter fun (c : ℕ) => decide (IsUnit (c : ZMod (N ^ 2)) ∧ decodedBit N c = b)).length := by
  rw [GoodBundle, coe_bundle_eq_map, List.filter_map, List.length_map]
  rfl

/-- The two failure probabilities at a supported node, given its single-lane failure estimate. -/
theorem bundle_tails (hoeffding : Statements.lem_hoeffding) (p : PMF ℕ) {n : ℕ} (hn : 1 ≤ n)
    (N : ℕ) (b : Bool)
    (hf : Pr[p, {c | ¬ (IsUnit (c : ZMod (N ^ 2)) ∧ decodedBit N c = b)}] ≤ 1 / 100) :
    Pr[(PMF.iid p n).map List.ofFn, {B | ¬ GoodBundle N B b}] ≤ Real.exp (-(n : ℝ) / 50) ∧
    Pr[(PMF.iid p n).map List.ofFn, {B | majorityBit (B.map (decodedBit N)) ≠ b}] ≤
      Real.exp (-(n : ℝ) / 4) := by
  classical
  let good (c : ℕ) := decide (IsUnit (c : ZMod (N ^ 2)) ∧ decodedBit N c = b)
  let bad (c : ℕ) := decide (¬ good c)
  let law := (PMF.iid p n).map List.ofFn
  have hp : Pr[p, {c | bad c}] ≤ 1 / 100 := by
    have hs : {c : ℕ | bad c} = {c : ℕ | ¬ (IsUnit (c : ZMod (N ^ 2)) ∧ decodedBit N c = b)} := by
      ext c
      simp only [Set.mem_ofPred_eq, bad, good, decide_eq_true_eq]
    rw [hs]
    exact hf
  have hcount (B : List ℕ) : B.length = (B.filter good).length + (B.filter bad).length := by
    simpa only [bad, ← List.countP_eq_length_filter] using B.length_eq_countP_add_countP good
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  constructor
  · have hsub : {B | ¬ GoodBundle N B b} ⊆ {B | (B.length : ℝ) * (1/8) ≤ (B.filter bad).length} := by
      intro B hB
      simp only [Set.mem_ofPred_eq, goodBundle_iff_filter] at hB
      change ¬ (7 * B.length ≤ 8 * (B.filter good).length) at hB
      have hi : B.length ≤ 8 * (B.filter bad).length := by
        have := hcount B
        omega
      have hi' : (B.length : ℝ) ≤ 8 * (B.filter bad).length := by exact_mod_cast hi
      change (B.length : ℝ) * (1/8) ≤ (B.filter bad).length
      linarith only [hi']
    exact (PMF.toOuterMeasure_toReal_mono law hsub).trans <|
      (iid_filter_tail hoeffding p bad hn hp (show (1/100 : ℝ) < 1/8 by norm_num)).trans <|
        Real.exp_le_exp.mpr (by nlinarith only [hn'])
  · have hsub : {B : List ℕ | majorityBit (B.map (decodedBit N)) ≠ b} ⊆
        {B : List ℕ | (B.length : ℝ) * (1/2) ≤ (B.filter bad).length} := by
      intro B hB
      change (B.length : ℝ) * (1/2) ≤ (B.filter bad).length
      by_contra! h
      have hi : 2 * (B.filter bad).length < B.length := by
        exact_mod_cast (show 2 * ((B.filter bad).length : ℝ) < B.length by linarith only [h])
      have hi' : B.length < 2 * (B.filter good).length := by
        have := hcount B
        omega
      apply hB
      rw [map_decodedBit_nat]
      exact majorityBit_eq_of_filter B (fun c : ℕ => decodedBit N (c : ZMod (N ^ 2))) good b
        (fun c hc => (of_decide_eq_true hc).2) hi'
    exact (PMF.toOuterMeasure_toReal_mono law hsub).trans <|
      (iid_filter_tail hoeffding p bad hn hp (show (1/100 : ℝ) < 1/2 by norm_num)).trans <|
        Real.exp_le_exp.mpr (by nlinarith only [hn'])

end LevelledHE.Lib.Lanes

end
