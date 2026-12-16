module

public import LevelledHE.Lib.GInfraAlt.GateSupport
import LevelledHE.Lib.GInfraAlt.GateFormal
import LevelledHE.Lib.GInfra.Predicate
import LevelledHE.Lib.GRead.GridBounds
import LevelledHE.Proofs.lem_g_predicate

/-! # Repeated residue-predicate lifting with reduced coefficients -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead Std

theorem distToInt_int_shift (x : ℝ) (z : ℤ) :
    distToInt (x + (z : ℝ)) = distToInt x := by
  rw [distToInt, distToInt, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]

theorem distToInt_add_le (x y : ℝ) : distToInt (x + y) ≤ distToInt x + distToInt y := by
  calc
    _ ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| := round_le _ _
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by rw [Int.cast_add]; ring_nf
    _ ≤ _ := abs_add_le _ _

private theorem degree_mono (p : Grid) : Monotone p.degree :=
  monotone_nat_of_le_succ (fun i => by rw [Grid.degree]; exact Nat.le_add_right _ _)

private theorem kappa_mono (p : Grid) : Monotone p.kappa := by
  intro i j hij
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul_right _ (degree_mono p (Nat.sub_le_sub_right hij 1))

private theorem kappa_pos (p : Grid) (i : ℕ) : 1 ≤ p.kappa i := by
  rw [Grid.kappa]
  omega

private theorem kappa_step (p : Grid) (i : ℕ) :
    p.kappa (i + 1) = p.E + 1 + p.degree i * p.j := by
  rw [Grid.kappa, Nat.add_sub_cancel]

/-- The per-predicate rounding error from the precision recurrence. -/
noncomputable def gateStepError (p : Grid) : ℝ := 1 / (2 : ℝ) ^ (p.E + 2)

private theorem step_error_bound (p : Grid) (i prime : ℕ) (hprime : 2 ≤ prime) :
    ((p.b + 1 : ℕ) : ℝ) ^ p.degree i /
        (2 * (prime : ℝ) ^ p.kappa (i + 1)) ≤ gateStepError p := by
  have hprime' : (2 : ℝ) ≤ prime := by exact_mod_cast hprime
  have hb : ((p.b + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ p.j := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (p.b + 1)
  have hpow : (((p.b + 1 : ℕ) : ℝ) ^ p.degree i) ≤ (2 : ℝ) ^ (p.degree i * p.j) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hb _
  have hpos : (0 : ℝ) < (prime : ℝ) := by linarith
  unfold gateStepError
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  calc
    _ ≤ (2 : ℝ) ^ (p.degree i * p.j) * (2 : ℝ) ^ (p.E + 2) := by gcongr
    _ = 2 * (2 : ℝ) ^ p.kappa (i + 1) := by
      rw [← pow_add, ← pow_succ', kappa_step]
      congr 1
      omega
    _ ≤ _ := by gcongr

private def gatePredicate {p : Grid} (left right : Fin p.c → Lane p) (v : GateVariable p) :
    ResiduePredicate p.b :=
  (gateLaneAt left right v.1).predicate v.2.1 v.2.2

private def liftStep (p : Grid) (left right : Fin p.c → Lane p)
    (acc : ℕ × MultilinearPolynomial ℚ) (v : GateVariable p) : ℕ × MultilinearPolynomial ℚ :=
  let predicate := gatePredicate left right v
  let exponent := p.kappa acc.1
  let modulus : ℤ := (predicate.prime : ℤ) ^ exponent
  (acc.1 + 1, multiplyPredicateWith predicate exponent (· % modulus) acc.2)

private theorem liftStep_spec (p : Grid) (hp : 1 ≤ p.b) (left right : Fin p.c → Lane p)
    (v : GateVariable p) (i : ℕ) (P : MultilinearPolynomial ℚ) (hP : P.Bounded p.b (p.degree i))
    (hi : i + 1 ≤ p.c * p.U) (actor : ℕ) (hactor : actor < 2 ^ p.b) :
    let R := (liftStep p left right (i + 1, P) v).2
    R.Bounded p.b (p.degree (i + 1)) ∧
      (∀ mask, (R.getD mask 0).den ∣ 2 * p.Q ^ p.kappa (p.c * p.U)) ∧
      distToInt ((R.eval actor : ℝ) -
        if gateVariableValue left right actor v then (P.eval actor : ℝ) else 0) ≤ gateStepError p := by
  let pred := gatePredicate left right v
  let κ := p.kappa (i + 1)
  have hprime : pred.prime.Prime := grid_prime p v.2.1
  have hpow : 0 < pred.prime ^ κ := pow_pos hprime.pos _
  obtain ⟨hdeg, hden, herr⟩ := lem_g_predicate p.b (p.degree i) ((p.b + 1) ^ p.degree i) κ pred P
    hprime (kappa_pos p (i + 1)) hP (bounded_size_upper P hP)
  have hstep : p.degree i + (2 * κ - 1) * (pred.prime - 1) ≤ p.degree (i + 1) := by
    change _ ≤ p.degree i + 2 * p.lastPrime * κ
    have hle : pred.prime ≤ p.lastPrime := grid_prime_le_lastPrime p hp v.2.1
    have h : (2 * κ - 1) * (pred.prime - 1) ≤ (2 * κ) * p.lastPrime :=
      Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.sub_le _ _).trans hle)
    rw [show (2 * p.lastPrime * κ) = (2 * κ) * p.lastPrime by ac_rfl]
    exact Nat.add_le_add_left h _
  change (multiplyPredicateWith pred κ (· % (pred.prime : ℤ) ^ κ) P).Bounded p.b _ ∧ _ ∧ _
  refine ⟨bounded_mono (GInfra.multiplyPredicate_mod_bounded pred κ P hpow hdeg) hstep, ?_, ?_⟩
  · intro mask
    obtain ⟨z, hz⟩ := GInfra.multiplyPredicate_mod_coefficient pred κ P mask hpow
    change ((multiplyPredicateWith pred κ (· % (pred.prime : ℤ) ^ κ) P).getD mask 0).den ∣ _
    rw [hz, Rat.add_intCast_den]
    exact (hden mask).trans (((pow_dvd_pow_of_dvd (grid_prime_dvd_Q p v.2.1) κ).trans
      (pow_dvd_pow _ (kappa_mono p hi))).trans (dvd_mul_left _ _))
  · obtain ⟨z, hz⟩ := GInfra.multiplyPredicate_mod_eval pred κ P actor hpow
    change distToInt (((multiplyPredicateWith pred κ (· % (pred.prime : ℤ) ^ κ) P).eval actor : ℚ) -
      if gateVariableValue left right actor v then (P.eval actor : ℝ) else 0) ≤ _
    rw [hz, Rat.cast_add, Rat.cast_intCast, show
      (gateVariableValue left right actor v) = pred.eval actor from
        gateVariableValue_eq_predicate left right actor v]
    rw [show (↑((multiplyPredicate pred κ P).eval actor) + (z : ℝ) -
      if pred.eval actor then (P.eval actor : ℝ) else 0) =
        (↑((multiplyPredicate pred κ P).eval actor) -
          if pred.eval actor then (P.eval actor : ℝ) else 0) + z by ring,
      distToInt_int_shift]
    have hv : (if pred.eval actor then (P.eval actor : ℝ) else 0) =
        (P2.bitNat (pred.eval actor) : ℝ) * (P.eval actor : ℝ) := by
      cases pred.eval actor <;> simp [P2.bitNat]
    rw [hv]
    exact (herr actor hactor).trans (by simpa only [Nat.cast_pow] using step_error_bound p i pred.prime hprime.two_le)

private def halfPolynomial : MultilinearPolynomial ℚ :=
  (∅ : MultilinearPolynomial ℚ).insert 0 (1 / 2)

private theorem halfPolynomial_bounded (p : Grid) : halfPolynomial.Bounded p.b (p.degree 0) := by
  apply bounded_iff.mpr
  intro m hm
  have h : m = 0 := (_root_.compare_eq_iff_eq.mp
    ((TreeMap.mem_insert.mp hm).resolve_right TreeMap.not_mem_emptyc)).symm
  subst m
  simp [Grid.degree]

private theorem halfPolynomial_den (p : Grid) (m : ℕ) :
    (halfPolynomial.getD m 0).den ∣ 2 * p.Q ^ p.kappa (p.c * p.U) := by
  simp only [halfPolynomial, TreeMap.getD_insert]
  split
  · have hd : (1 / 2 : ℚ).den ∣ 2 := by
      exact_mod_cast (show ((1 / 2 : ℚ).den : ℤ) ∣ 2 by
        simpa only [Rat.divInt_eq_div, Int.cast_one, Int.cast_ofNat] using Rat.den_dvd 1 2)
    exact hd.trans (dvd_mul_right 2 _)
  · simp

private theorem liftFold_spec (p : Grid) (hp : 1 ≤ p.b) (left right : Fin p.c → Lane p)
    (term : List (GateVariable p)) (i : ℕ) (P : MultilinearPolynomial ℚ)
    (hP : P.Bounded p.b (p.degree i))
    (hden : ∀ mask, (P.getD mask 0).den ∣ 2 * p.Q ^ p.kappa (p.c * p.U))
    (hi : i + term.length ≤ p.c * p.U) (actor : ℕ) (hactor : actor < 2 ^ p.b)
    (target err : ℝ) (herr : distToInt ((P.eval actor : ℝ) - target) ≤ err) :
    let R := (term.foldl (liftStep p left right) (i + 1, P)).2
    R.Bounded p.b (p.degree (i + term.length)) ∧
      (∀ mask, (R.getD mask 0).den ∣ 2 * p.Q ^ p.kappa (p.c * p.U)) ∧
      distToInt ((R.eval actor : ℝ) -
        if term.all (gateVariableValue left right actor) then target else 0) ≤
          err + term.length * gateStepError p := by
  induction term generalizing i P target err with
  | nil => simpa using And.intro hP (And.intro hden herr)
  | cons v term ih =>
    let step := liftStep p left right (i + 1, P) v
    have hs : i + 1 ≤ p.c * p.U := by simp only [List.length_cons] at hi; omega
    obtain ⟨hdeg', hden', herr'⟩ := liftStep_spec p hp left right v i P hP hs actor hactor
    have hix : i + 1 + term.length ≤ p.c * p.U := by simp only [List.length_cons] at hi; omega
    have htarget : distToInt ((step.2.eval actor : ℝ) -
        if gateVariableValue left right actor v then target else 0) ≤ (err + gateStepError p) := by
      by_cases hv : gateVariableValue left right actor v = true
      · simp only [step, hv, ite_true] at herr' ⊢
        rw [show (↑((liftStep p left right (i + 1, P) v).2.eval actor) - target : ℝ) =
          (↑((liftStep p left right (i + 1, P) v).2.eval actor) - ↑(P.eval actor)) +
            (↑(P.eval actor) - target) by ring]
        exact (distToInt_add_le _ _).trans (by linarith)
      · have hnon : 0 ≤ err := (abs_nonneg _).trans herr
        simp only [step, ite_eq_right hv] at herr' ⊢
        linarith
    specialize ih (i + 1) step.2 hdeg' hden' hix
      (if gateVariableValue left right actor v then target else 0) (err + gateStepError p) htarget
    have hstep : step.1 = i + 2 := rfl
    rw [show (i + 1 + 1) = step.1 from hstep.symm] at ih
    change (term.foldl (liftStep p left right) (step.1, step.2)).2.Bounded _ _ ∧ _ ∧ _
    rcases ih with ⟨hd, hn, he⟩
    rw [show i + (v :: term).length = i + 1 + term.length by simp only [List.length_cons]; omega]
    refine ⟨hd, hn, ?_⟩
    have hall : (if (v :: term).all (gateVariableValue left right actor) then target else 0) =
      (if term.all (gateVariableValue left right actor) then
        (if gateVariableValue left right actor v then target else 0) else 0) := by
      cases hv : gateVariableValue left right actor v <;>
        cases ht : term.all (gateVariableValue left right actor) <;> simp [List.all_cons, hv, ht]
    rw [hall]
    refine he.trans_eq ?_
    push_cast [List.length_cons]
    ring

/-- A computed lifted monomial has the prescribed support and denominator and accumulates
at most one rounding error for each predicate. -/
theorem liftGateMonomial_spec (p : Grid) (hp : 1 ≤ p.b) (left right : Fin p.c → Lane p)
    (term : List (GateVariable p)) (hlen : term.length ≤ p.c * p.U) (actor : ℕ)
    (hactor : actor < 2 ^ p.b) :
    let R := liftGateMonomial p left right term
    R.Bounded p.b p.g ∧
      (∀ mask, (R.getD mask 0).den ∣ 2 * p.Q ^ p.kappa (p.c * p.U)) ∧
      distToInt ((R.eval actor : ℝ) -
        (P2.bitNat (term.all (gateVariableValue left right actor)) : ℝ) / 2) ≤
          term.length * gateStepError p := by
  dsimp only
  rw [show liftGateMonomial p left right term =
    (term.foldl (liftStep p left right) (1, halfPolynomial)).2 from rfl]
  have heval : halfPolynomial.eval actor = 1 / 2 := by
    have hhalf : halfPolynomial = (∅ : MultilinearPolynomial ℚ).addTerm id 0 (1 / 2) := by
      simp [halfPolynomial, MultilinearPolynomial.addTerm]
    rw [hhalf, eval_addConstant, eval_empty, zero_add]
  have herr : distToInt ((halfPolynomial.eval actor : ℝ) - 1 / 2) ≤ 0 := by
    rw [heval]
    norm_num [distToInt]
  obtain ⟨hdeg, hden, he⟩ := liftFold_spec p hp left right term 0 halfPolynomial
    (halfPolynomial_bounded p) (halfPolynomial_den p) (by simpa using hlen) actor hactor
    (1 / 2) 0 herr
  have hdeg' : p.degree (0 + term.length) ≤ p.g := by
    apply degree_mono p
    simpa only [Grid.g, zero_add] using hlen
  refine ⟨bounded_mono hdeg hdeg', hden, ?_⟩
  cases ht : term.all (gateVariableValue left right actor)
  · simpa only [ht, Bool.false_eq_true, ite_false, P2.bitNat, Nat.cast_zero, zero_div, zero_add] using he
  · simpa only [ht, ite_true, P2.bitNat, Nat.cast_one, zero_add] using he

end LevelledHE.Lib.GInfraAlt
end
