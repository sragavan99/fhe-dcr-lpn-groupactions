module

public import LevelledHE.Lib.GInfraAlt.GateLift
public import LevelledHE.Lib.GInfraAlt.GateExpansion
import LevelledHE.Lib.GRead.MultilinearEval

/-! # Bounds for the computed rational gate polynomial -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead Std

private def normalizeCoeff (q : ℚ) : ℚ := q - (⌊q⌋ : ℤ)

private def CoeffBounds (common : ℕ) (P : MultilinearPolynomial ℚ) : Prop :=
  ∀ m, 0 ≤ P.getD m 0 ∧ P.getD m 0 < 1 ∧ (P.getD m 0).den ∣ common

private theorem addTerm_normalized_coeffBounds (common : ℕ) (P : MultilinearPolynomial ℚ)
    (hP : CoeffBounds common P) (m : ℕ) (a : ℚ) (ha : a.den ∣ common) :
    CoeffBounds common (P.addTerm normalizeCoeff m a) := by
  intro k
  rw [getD_addTerm]
  by_cases h : m = k
  · subst k
    rw [ite_eq_left rfl]
    refine ⟨Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
    unfold normalizeCoeff
    rw [Rat.sub_intCast_den]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (hP m).2.2 ha)
  · rw [ite_eq_right h]
    exact hP k

private theorem add_normalized_coeffBounds (common : ℕ) (P Q : MultilinearPolynomial ℚ)
    (hP : CoeffBounds common P) (hQ : ∀ m, (Q.getD m 0).den ∣ common) :
    CoeffBounds common (P.add normalizeCoeff Q) := by
  rw [MultilinearPolynomial.add, TreeMap.foldl_eq_foldl_toList]
  refine foldl_preserves _ _ (P := CoeffBounds common) P hP ?_
  intro ⟨m, a⟩ hmem R hR
  exact addTerm_normalized_coeffBounds common R hR m a
    ((getD_of_mem_toList hmem).symm ▸ hQ m)

private theorem addTerm_normalized_eval (P : MultilinearPolynomial ℚ)
    (actor m : ℕ) (a : ℚ) :
    ∃ z : ℤ, (P.addTerm normalizeCoeff m a).eval actor =
        P.eval actor + (if m &&& actor = m then a else 0) + (z : ℚ) := by
  let Q := P.addTerm normalizeCoeff m a
  let R := P.addTerm id m a
  let keys := insert m P.keys.toFinset
  have hsub (reduce : ℚ → ℚ) : (P.addTerm reduce m a).keys.toFinset ⊆ keys := by
    intro k hk
    rcases mem_addTerm (TreeMap.mem_keys.mp (List.mem_toFinset.mp hk)) with rfl | hk
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (TreeMap.mem_keys.mpr hk))
  let winding := fun k => if k = m ∧ k &&& actor = k
    then -⌊P.getD m 0 + a⌋ else (0 : ℤ)
  refine ⟨∑ k ∈ keys, winding k, ?_⟩
  rw [← eval_addTerm]
  change Q.eval actor = R.eval actor + _
  rw [eval_eq_sum_of_subset Q actor (hsub normalizeCoeff), eval_eq_sum_of_subset R actor (hsub id),
    Int.cast_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Q, R, getD_addTerm, id_eq, winding]
  by_cases hk : k = m
  · subst k
    by_cases h : m &&& actor = m <;> simp [h, normalizeCoeff, sub_eq_add_neg]
  · by_cases h : k &&& actor = k <;> simp [hk, Ne.symm hk, h]

private theorem fold_normalized_eval {A : Type} (pool : List A) (P : MultilinearPolynomial ℚ)
    (step : MultilinearPolynomial ℚ → A → MultilinearPolynomial ℚ) (value : A → ℚ)
    (actor : ℕ)
    (hstep : ∀ a ∈ pool, ∀ Q, ∃ z : ℤ, (step Q a).eval actor =
      Q.eval actor + value a + (z : ℚ)) :
    ∃ z : ℤ, (pool.foldl step P).eval actor = P.eval actor + (pool.map value).sum + (z : ℚ) := by
  induction pool generalizing P with
  | nil => exact ⟨0, by simp⟩
  | cons a pool ih =>
    obtain ⟨z, hz⟩ := hstep a List.mem_cons_self P
    obtain ⟨w, hw⟩ := ih (step P a) (fun x hx => hstep x (List.mem_cons_of_mem _ hx))
    refine ⟨z + w, ?_⟩
    rw [List.foldl_cons, hw, hz, List.map_cons, List.sum_cons, Int.cast_add]
    ring

private theorem add_normalized_eval (P Q : MultilinearPolynomial ℚ) (actor : ℕ) :
    ∃ z : ℤ, (P.add normalizeCoeff Q).eval actor = P.eval actor + Q.eval actor + (z : ℚ) := by
  rw [MultilinearPolynomial.add, TreeMap.foldl_eq_foldl_toList, eval_eq_list_sum Q]
  exact fold_normalized_eval _ _ _ _ _ (fun (m, a) _ R => addTerm_normalized_eval R actor m a)

private theorem distToInt_list_sum_le {A : Type} (l : List A) (f : A → ℝ) (B : ℝ)
    (h : ∀ x ∈ l, distToInt (f x) ≤ B) :
    distToInt (l.map f).sum ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp [distToInt]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (distToInt_add_le _ _).trans (by
      have ha := h a List.mem_cons_self
      have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      linarith)

private theorem eval_sum_minus_target {A : Type} (l : List A) (value : A → ℚ) (bit : A → Bool) :
    ((l.map value).sum : ℝ) - ((l.countP bit : ℕ) : ℝ) / 2 =
      (l.map (fun x => (value x : ℝ) - (P2.bitNat (bit x) : ℝ) / 2)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, Rat.cast_add, Nat.cast_add]
    have hb : (if bit x then 1 else 0 : ℕ) = P2.bitNat (bit x) := rfl
    rw [hb]
    linarith only [ih]

private theorem gate_error_bound (p : Grid) :
    (2 : ℝ) ^ p.W * (p.c * p.U : ℕ) * gateStepError p ≤ 1 / (2 : ℝ) ^ 20 := by
  let n := p.c * p.U
  let k := Nat.clog 2 (n + 1)
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.le_succ n).trans (Nat.le_pow_clog (by decide : 1 < 2) (n + 1))
  calc
    _ ≤ (2 : ℝ) ^ p.W * (2 : ℝ) ^ k * gateStepError p := by
      have hh : 0 ≤ gateStepError p := by unfold gateStepError; positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) hh
    _ = (2 : ℝ) ^ (p.W + k) / (2 : ℝ) ^ (p.W + k + 22) := by
      rw [← pow_add]
      change _ * (1 / (2 : ℝ) ^ (p.E + 2)) = _
      rw [show p.E + 2 = p.W + k + 22 from by simp [Grid.E, k, n], mul_one_div]
    _ = 1 / (2 : ℝ) ^ 22 := by
      rw [pow_add (2 : ℝ) (p.W + k) 22, div_mul_eq_div_div, div_self (by positivity : (2 : ℝ) ^ (p.W + k) ≠ 0)]
    _ ≤ _ := by norm_num

/-- The algebraic first conjunct of `lem_g_gate` for the computed polynomial. -/
theorem gatePolynomial_algebraic :
    ∀ (p : Grid), 1 ≤ p.b →
    ∀ (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
      let coefficients := gateCoefficients p F left right
      let common := 2 * p.Q ^ p.kappa (p.c * p.U)
      (gatePolynomial p F left right).Bounded p.b p.g ∧
      (∀ I, 0 ≤ coefficients I ∧ coefficients I < 1 ∧ (coefficients I).den ∣ common) ∧
      ∀ actor : ℕ, actor < 2 ^ p.b →
        distToInt ((dictionaryValue p coefficients actor : ℝ) -
          (P2.bitNat (gateRead F left right actor) : ℝ) / 2) ≤ 1 / (2 : ℝ) ^ 20 := by
  intro p hp F left right
  obtain ⟨_, _, _, hlen, hdegree, _, hparity⟩ := gateExpansion_algebraic p hp F left right
  let expansion := gateExpansion p F left right
  let P := gatePolynomial p F left right
  let V := liftGateMonomial p left right
  let common := 2 * p.Q ^ p.kappa (p.c * p.U)
  let step := fun (Q : MultilinearPolynomial ℚ) term => Q.add normalizeCoeff (V term)
  have hzero : 0 < 2 ^ p.b := Nat.two_pow_pos _
  have hV (term : List (GateVariable p)) (ht : term ∈ expansion) :=
    liftGateMonomial_spec p hp left right term (hdegree term ht).2 0 hzero
  have hP : P.Bounded p.b p.g := by
    change (expansion.foldl step ∅).Bounded _ _
    refine foldl_preserves expansion step (P := fun Q => Q.Bounded p.b p.g) ∅
      (bounded_empty _ _) ?_
    exact fun term ht Q hQ => bounded_add hQ (hV term ht).1
  have hC : CoeffBounds common P := by
    change CoeffBounds common (expansion.foldl step ∅)
    have hinit : CoeffBounds common ∅ := by intro m; simp
    refine foldl_preserves expansion step (P := CoeffBounds common) ∅ hinit ?_
    exact fun term ht Q hQ => add_normalized_coeffBounds common Q (V term) hQ (hV term ht).2.1
  refine ⟨hP, fun I => hC (monomialMask (p.dictionaryList.get I)), ?_⟩
  intro actor hactor
  change distToInt ((dictionaryValue p (fun I => P.getD (monomialMask (p.dictionaryList.get I)) 0) actor : ℝ)
    - (P2.bitNat (gateRead F left right actor) : ℝ) / 2) ≤ _
  rw [dictionaryValue_eq_eval p P hP]
  obtain ⟨z, hz⟩ := fold_normalized_eval expansion ∅ step (fun term => (V term).eval actor) actor
    (fun term _ Q => add_normalized_eval Q (V term) actor)
  have heval : P.eval actor = (expansion.map (fun term => (V term).eval actor)).sum + (z : ℚ) := by
    change (expansion.foldl step ∅).eval actor = _
    simpa only [eval_empty, zero_add] using hz
  let bit := fun term : List (GateVariable p) => term.all (gateVariableValue left right actor)
  obtain ⟨w, hw⟩ := hparity actor hactor
  change (P2.bitNat (gateRead F left right actor) : ℚ) / 2 -
    (expansion.countP bit : ℚ) / 2 = w at hw
  have hwR : (P2.bitNat (gateRead F left right actor) : ℝ) / 2 -
    (expansion.countP bit : ℝ) / 2 = w := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hw
    push_cast at h
    exact h
  have hshift : ((P.eval actor : ℚ) : ℝ) - (P2.bitNat (gateRead F left right actor) : ℝ) / 2 =
      (((expansion.map (fun term => (V term).eval actor)).sum : ℚ) : ℝ) -
        (expansion.countP bit : ℝ) / 2 + (z - w : ℤ) := by
    rw [heval, Rat.cast_add, Rat.cast_intCast, Int.cast_sub]
    linarith only [hwR]
  rw [hshift, distToInt_int_shift, eval_sum_minus_target]
  refine (distToInt_list_sum_le expansion _ ((p.c * p.U : ℕ) * gateStepError p) ?_).trans ?_
  · intro term ht
    have hspec := (liftGateMonomial_spec p hp left right term (hdegree term ht).2 actor hactor).2.2
    have hpos : 0 ≤ gateStepError p := by unfold gateStepError; positivity
    exact hspec.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (hdegree term ht).2) hpos)
  · refine _root_.le_trans ?_ (gate_error_bound p)
    have hpos : 0 ≤ (p.c * p.U : ℕ) * gateStepError p := by unfold gateStepError; positivity
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hpos

end LevelledHE.Lib.GInfraAlt
end
