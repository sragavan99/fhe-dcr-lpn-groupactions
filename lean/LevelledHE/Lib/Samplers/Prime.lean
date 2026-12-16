module

public import LevelledHE.Lib.Samplers.Retry
public import LevelledHE.Sanity.Assumptions
public import CslibFrontier.Probability.PMF.Pointwise

/-! Prime rejection sampling and the law of the resulting modulus. -/

@[expose] public section

namespace LevelledHE.Lib.Samplers

open Cslib Cslib.Probability Cslib.Crypto
open LevelledHE.Sanity.Samplers
open scoped ENNReal

def intervalPrimes (t : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ (t - 1)) (2 ^ t)).filter Nat.Prime

private def primeChoices (t : ℕ) : Option ℕ → Finset ℕ
  | none => intervalPrimes t
  | some p => (intervalPrimes t).erase p

private theorem mem_primeChoices (t : ℕ) (avoid : Option ℕ) (x : ℕ) :
    x ∈ primeChoices t avoid ↔ x ∈ Finset.Ico (2 ^ (t - 1)) (2 ^ t) ∧
      (SamplerRequest.prime t 0 avoid).sampler.good x := by
  cases avoid with
  | none => simp [primeChoices, intervalPrimes, SamplerRequest.sampler]
  | some p =>
    simp only [primeChoices, intervalPrimes, Finset.mem_erase, Finset.mem_filter,
      SamplerRequest.sampler]
    constructor
    · rintro ⟨hne, hi, hp⟩
      exact ⟨hi, hp, fun e => hne (Option.some.inj e)⟩
    · rintro ⟨hi, hp, hne⟩
      exact ⟨fun e => hne (congrArg some e), hi, hp⟩

private theorem eval_prime_proposal (t v : ℕ) (ht : 1 ≤ t) (avoid : Option ℕ) (x : ℕ) :
    ProbComp.eval (SamplerRequest.prime t v avoid).sampler.attempt x =
      if x ∈ Finset.Ico (2 ^ (t - 1)) (2 ^ t) then ((2 : ℝ≥0∞) ^ (t - 1))⁻¹ else 0 := by
  change ProbComp.eval (primeAttempt t) x = _
  simpa only [Finset.mem_Ico] using eval_primeAttempt t ht x

private theorem card_primeChoices_bound (t : ℕ) (avoid : Option ℕ) :
    (intervalPrimes t).card ≤ (primeChoices t avoid).card + 1 := by
  cases avoid with
  | none => exact Nat.le_succ _
  | some p =>
    by_cases hp : p ∈ intervalPrimes t
    · rw [primeChoices, Finset.card_erase_of_mem hp]
      have h := Finset.card_pos.mpr ⟨p, hp⟩
      omega
    · rw [primeChoices, Finset.erase_eq_of_notMem hp]
      exact Nat.le_succ _

private theorem four_mul_le_two_pow_pred (t : ℕ) (ht : 6 ≤ t) :
    4 * t ≤ 2 ^ (t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n + 1 - 1 = n - 1 + 1 by omega, pow_succ]
    omega

private theorem prime_card_lower (t : ℕ) (ht : 64 ≤ t) (avoid : Option ℕ)
    (hc : (2 ^ (t - 1) : ℝ) / (2 * t) < ((intervalPrimes t).card : ℝ)) :
    (2 ^ (t - 1) : ℝ) / (4 * t) < ((primeChoices t avoid).card : ℝ) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hsize : 4 * (t : ℝ) ≤ 2 ^ (t - 1) := by
    exact_mod_cast four_mul_le_two_pow_pred t (by omega)
  have hs : (2 ^ (t - 1) : ℝ) / (4 * t) + 1 ≤ (2 ^ (t - 1) : ℝ) / (2 * t) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (2 ^ (t - 1) : ℝ) / 2 + 2 * t := by
        field_simp
        ring
      _ ≤ _ := by linarith
  have hcard : ((intervalPrimes t).card : ℝ) ≤ ((primeChoices t avoid).card : ℝ) + 1 := by
    exact_mod_cast card_primeChoices_bound t avoid
  linarith

private theorem successProb_prime_eq (t v : ℕ) (ht : 1 ≤ t) (avoid : Option ℕ) :
    (SamplerRequest.prime t v avoid).sampler.successProb =
      ((primeChoices t avoid).card : ℝ≥0∞) / 2 ^ (t - 1) := by
  rw [div_eq_mul_inv]
  exact successProb_of_uniform _ _ _ (((2 : ℝ≥0∞) ^ (t - 1))⁻¹) (by simp)
    (eval_prime_proposal t v ht avoid) (mem_primeChoices t avoid)

theorem prime_sampler_success (t v : ℕ) (ht : 64 ≤ t)
    (hc : (2 ^ (t - 1) : ℝ) / (2 * t) < ((intervalPrimes t).card : ℝ)) (avoid : Option ℕ) :
    1 / (4 * (t : ℝ≥0∞)) ≤ (SamplerRequest.prime t v avoid).sampler.successProb := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have he : (1 : ℝ) / (4 * t) ≤ ((primeChoices t avoid).card : ℝ) / 2 ^ (t - 1) := by
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, one_mul]
    exact (prime_card_lower t ht avoid hc).le
  have h := ENNReal.ofReal_le_ofReal he
  rw [successProb_prime_eq t v (by omega) avoid]
  simpa only [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 4 * t),
    ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2 ^ (t - 1)),
    ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_natCast, show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
    show ENNReal.ofReal (4 : ℝ) = 4 by norm_num] using h

theorem prime_sampler_exhaustion (t v : ℕ) (ht : 64 ≤ t)
    (hc : (2 ^ (t - 1) : ℝ) / (2 * t) < ((intervalPrimes t).card : ℝ)) (avoid : Option ℕ) :
    (SamplerRequest.prime t v avoid).sampler.exhaustion ≤
      ENNReal.ofReal (Real.exp (-8 * (v : ℝ) ^ 2)) := by
  let s := (SamplerRequest.prime t v avoid).sampler
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hs : ENNReal.ofReal (1 / (4 * (t : ℝ))) ≤ s.successProb := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    simpa using prime_sampler_success t v ht hc avoid
  have he := exhaustion_le_exp s (1 / (4 * (t : ℝ))) (by positivity) hs
  convert he using 3
  change -8 * (v : ℝ) ^ 2 = -((32 * t * v ^ 2 : ℕ) : ℝ) * (1 / (4 * (t : ℝ)))
  push_cast
  field_simp
  ring

private theorem primeChoices_nonempty (t : ℕ) (ht : 64 ≤ t)
    (hc : (2 ^ (t - 1) : ℝ) / (2 * t) < ((intervalPrimes t).card : ℝ)) (avoid : Option ℕ) :
    (primeChoices t avoid).Nonempty := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  apply Finset.card_pos.mp
  have h := (lt_trans (by positivity) (prime_card_lower t ht avoid hc))
  exact_mod_cast h

private theorem exact_prime (t v : ℕ) (ht : 64 ≤ t)
    (hc : (2 ^ (t - 1) : ℝ) / (2 * t) < ((intervalPrimes t).card : ℝ)) (avoid : Option ℕ) :
    (SamplerRequest.prime t v avoid).sampler.exact none = 0 ∧
    ∀ p : ℕ, (SamplerRequest.prime t v avoid).sampler.exact (some p) =
      if p ∈ primeChoices t avoid then ((primeChoices t avoid).card : ℝ≥0∞)⁻¹ else 0 :=
  exact_of_uniform _ _ _ (((2 : ℝ≥0∞) ^ (t - 1))⁻¹) (by simp) (by simp)
    (eval_prime_proposal t v (by omega) avoid) (mem_primeChoices t avoid)
    (primeChoices_nonempty t ht hc avoid)

private theorem evalWith_drawModulus_some (κ : SamplerRequest → PMF (Option ℕ))
    (t v p q : ℕ) :
    OracleComp.evalWith κ (drawModulus t v) (some (p, q)) =
      κ (.prime t v none) (some p) * κ (.prime t v (some p)) (some q) := by
  have hinner (a : ℕ) :
      OracleComp.evalWith κ (drawPrime t v (some a) >>= fun
        | none => pure none
        | some b => pure (some (a, b))) (some (p, q)) =
      if a = p then κ (.prime t v (some a)) (some q) else 0 := by
    classical
    unfold drawPrime
    rw [OracleComp.evalWith_bind, OracleComp.evalWith_query, PMF.bind_apply, tsum_eq_single (some q)]
    · by_cases hap : a = p
      · subst a
        simp [OracleComp.evalWith_pure, PMF.pure_apply]
      · simp [OracleComp.evalWith_pure, PMF.pure_apply, Prod.ext_iff, hap, Ne.symm hap]
    · rintro (_ | b) hb
      · simp [OracleComp.evalWith_pure, PMF.pure_apply]
      · have hqb : q ≠ b := fun h => hb (h ▸ rfl)
        simp [OracleComp.evalWith_pure, PMF.pure_apply, Prod.ext_iff, hqb]
  unfold drawModulus
  rw [OracleComp.evalWith_bind,
    show OracleComp.evalWith κ (drawPrime t v none) = κ (.prime t v none) from
      OracleComp.evalWith_query _ _, PMF.bind_apply, tsum_eq_single (some p)]
  · exact congrArg (κ (.prime t v none) (some p) * ·) ((hinner p).trans (ite_eq_left rfl))
  · rintro (_ | a) ha
    · simp [OracleComp.evalWith_pure, PMF.pure_apply]
    · have haz : a ≠ p := fun h => ha (h ▸ rfl)
      exact (congrArg (κ (.prime t v none) (some a) * ·)
        ((hinner a).trans (ite_eq_right haz))).trans (mul_zero _)

private theorem evalWith_drawModulus_none (κ : SamplerRequest → PMF (Option ℕ))
    (t v : ℕ) (hκ : ∀ avoid, κ (.prime t v avoid) none = 0) :
    OracleComp.evalWith κ (drawModulus t v) none = 0 := by
  have hinner (a : ℕ) :
      OracleComp.evalWith κ (drawPrime t v (some a) >>= fun
        | none => pure none
        | some b => pure (some (a, b))) none = 0 := by
    unfold drawPrime
    rw [OracleComp.evalWith_bind, OracleComp.evalWith_query, PMF.bind_apply, tsum_eq_single none]
    · simp [hκ]
    · rintro (_ | b) hb
      · exact (hb rfl).elim
      · simp [OracleComp.evalWith_pure, PMF.pure_apply]
  unfold drawModulus
  rw [OracleComp.evalWith_bind,
    show OracleComp.evalWith κ (drawPrime t v none) = κ (.prime t v none) from
      OracleComp.evalWith_query _ _, PMF.bind_apply, tsum_eq_single none]
  · simp [hκ]
  · rintro (_ | a) ha
    · exact (ha rfl).elim
    · exact (congrArg (κ (.prime t v none) (some a) * ·) (hinner a)).trans (mul_zero _)

private def orderedPrimePairs (t : ℕ) : Finset (Option (ℕ × ℕ)) :=
  (((intervalPrimes t) ×ˢ (intervalPrimes t)).filter (fun d => d.1 ≠ d.2)).image some

private theorem mem_orderedPrimePairs_some (t p q : ℕ) :
    some (p, q) ∈ orderedPrimePairs t ↔ p ∈ intervalPrimes t ∧ q ∈ primeChoices t (some p) := by
  simp [orderedPrimePairs, primeChoices, Finset.mem_filter, Finset.mem_product, ne_comm,
    and_assoc, and_left_comm]

private theorem dcrPairs_witness (t : ℕ) (ht : 3 ≤ t) (p q : ℕ)
    (h : some (p, q) ∈ orderedPrimePairs t) :
    ∃ d ∈ dcrPairs t, (d : BalancedModulus.Desc).val = (p, q) := by
  obtain ⟨hp, hq⟩ := (mem_orderedPrimePairs_some t p q).mp h
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)
  have hpI := Finset.mem_Ico.mp hp'.1
  have hqI := Finset.mem_Ico.mp hq'.1
  have hpq := (Finset.ne_of_mem_erase hq).symm
  let d : BalancedModulus.Desc :=
    ⟨(p, q), Sanity.Assumptions.valid_of_mem_interval ht hp'.2 hq'.2 hpq
      hpI.1 hpI.2 hqI.1 hqI.2⟩
  exact ⟨d, (Sanity.Assumptions.mem_dcrPairs d).mpr ⟨hp'.1, hq'.1⟩, rfl⟩

private theorem mem_orderedPrimePairs_of_dcrPairs (t : ℕ) {d : BalancedModulus.Desc}
    (hd : d ∈ dcrPairs t) : some d.val ∈ orderedPrimePairs t := by
  have hI := (Sanity.Assumptions.mem_dcrPairs d).mp hd
  rcases d with ⟨⟨p, q⟩, hv⟩
  exact (mem_orderedPrimePairs_some t p q).mpr
    ⟨Finset.mem_filter.mpr ⟨hI.1, hv.prime_fst⟩,
     Finset.mem_erase.mpr ⟨hv.fst_ne_snd.symm, Finset.mem_filter.mpr ⟨hI.2, hv.prime_snd⟩⟩⟩

private theorem dcr_pointwise (t : ℕ) (ht : 3 ≤ t) (hD : (dcrPairs t).Nonempty)
    (o : Option (ℕ × ℕ)) :
    ((dcrModulusLaw t).map fun d => some d.val) o =
      if o ∈ orderedPrimePairs t then ((dcrPairs t).card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  unfold dcrModulusLaw
  rw [dite_eq_left hD]
  by_cases ho : o ∈ orderedPrimePairs t
  · rw [ite_eq_left ho]
    rcases o with _ | ⟨p, q⟩
    · simp [orderedPrimePairs] at ho
    · obtain ⟨d, hd, hval⟩ := dcrPairs_witness t ht p q ho
      rw [Cslib.Probability.PMF.map_apply_eq_of_unique _
          (f := fun d : BalancedModulus.Desc => some d.val) (a₀ := d) (congrArg some hval),
        PMF.uniformOfFinset_apply, ite_eq_left hd]
      intro e _ he
      exact Subtype.ext (Option.some.inj he |>.trans hval.symm)
  · rw [ite_eq_right ho, PMF.map_apply]
    refine (tsum_congr (g := fun _ : BalancedModulus.Desc => (0 : ℝ≥0∞)) fun d => ?_).trans
      tsum_zero
    split_ifs with he
    · by_cases hd : d ∈ dcrPairs t
      · exact (ho (he.symm ▸ mem_orderedPrimePairs_of_dcrPairs t hd)).elim
      · rw [PMF.uniformOfFinset_apply, ite_eq_right hd]
    · rfl

private theorem pmf_eq_of_uniform_on {α : Type} [DecidableEq α] {p q : PMF α} {S : Finset α}
    (hne : S.Nonempty) {a b : ℝ≥0∞} (hp : ∀ x, p x = if x ∈ S then a else 0)
    (hq : ∀ x, q x = if x ∈ S then b else 0) : p = q := by
  have hsum (μ : PMF α) (m : ℝ≥0∞) (hm : ∀ x, μ x = if x ∈ S then m else 0) :
      (S.card : ℝ≥0∞) * m = 1 := by
    have htotal : μ.toOuterMeasure (S : Set α) = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (fun x hx => by
        by_contra h
        exact (PMF.mem_support_iff _ _).mp hx (by rw [hm, ite_eq_right (show x ∉ S from h)]))
    rwa [PMF.toOuterMeasure_apply_finset,
      Finset.sum_congr rfl (fun x hx => by rw [hm, ite_eq_left hx]),
      Finset.sum_const, nsmul_eq_mul] at htotal
  have he : a = b := (ENNReal.mul_right_inj
    (by exact_mod_cast (Finset.card_ne_zero.mpr hne)) (by simp)).mp
    ((hsum p a hp).trans (hsum q b hq).symm)
  exact PMF.ext fun x => by rw [hp, hq, he]

theorem exact_drawModulus (t v : ℕ) (ht : 64 ≤ t)
    (hc : (2 ^ (t - 1) : ℝ) / (2 * t) < ((intervalPrimes t).card : ℝ)) :
    DrawComp.exactEval (drawModulus t v) = (dcrModulusLaw t).map fun d => some d.val := by
  classical
  obtain ⟨p, hp⟩ := primeChoices_nonempty t ht hc none
  obtain ⟨q, hq⟩ := primeChoices_nonempty t ht hc (some p)
  have hpair := (mem_orderedPrimePairs_some t p q).mpr ⟨hp, hq⟩
  obtain ⟨d, hd, _⟩ := dcrPairs_witness t (by omega) p q hpair
  refine pmf_eq_of_uniform_on ⟨_, hpair⟩
    (a := ((intervalPrimes t).card : ℝ≥0∞)⁻¹ *
      (((intervalPrimes t).card - 1 : ℕ) : ℝ≥0∞)⁻¹) ?_
    (dcr_pointwise t (by omega) ⟨d, hd⟩)
  intro o
  unfold DrawComp.exactEval exactRun
  rcases o with _ | ⟨p, q⟩
  · rw [evalWith_drawModulus_none _ t v (fun a => (exact_prime t v ht hc a).1)]
    simp [orderedPrimePairs]
  · rw [evalWith_drawModulus_some, (exact_prime t v ht hc none).2 p,
      (exact_prime t v ht hc (some p)).2 q]
    have hpair := mem_orderedPrimePairs_some t p q
    by_cases hp : p ∈ primeChoices t none
    · by_cases hq : q ∈ primeChoices t (some p)
      · rw [ite_eq_left hp, ite_eq_left hq, ite_eq_left (hpair.mpr ⟨hp, hq⟩),
          show (primeChoices t (some p)).card = (intervalPrimes t).card - 1 from
            Finset.card_erase_of_mem hp]
        rfl
      · rw [ite_eq_right hq, mul_zero, ite_eq_right (fun h => hq (hpair.mp h).2)]
    · rw [ite_eq_right hp, zero_mul, ite_eq_right (fun h => hp (hpair.mp h).1)]

theorem capped_drawModulus (t v : ℕ) (ht : 64 ≤ t)
    (hc : (2 ^ (t - 1) : ℝ) / (2 * t) < ((intervalPrimes t).card : ℝ)) (pq : ℕ × ℕ) :
    ProbComp.eval (DrawComp.run (drawModulus t v)) (some pq) =
      (1 - ProbComp.eval (DrawComp.run (drawModulus t v)) none) *
        ((dcrModulusLaw t).map Subtype.val) pq := by
  classical
  obtain ⟨p₀, hp₀⟩ := primeChoices_nonempty t ht hc none
  let s := fun a => (SamplerRequest.prime t v a).sampler
  let C := ProbComp.eval (DrawComp.run (drawModulus t v))
  let E := DrawComp.exactEval (drawModulus t v)
  let w := (1 - (s none).exhaustion) * (1 - (s (some p₀)).exhaustion)
  have hs (a : Option ℕ) : (s a).successProb ≠ 0 := by
    have h := prime_sampler_success t v ht hc a
    exact ne_of_gt ((ENNReal.div_pos (by simp) (ENNReal.mul_ne_top (by simp) (by simp))).trans_le h)
  have heq (p : ℕ) (hp : p ∈ intervalPrimes t) :
      (s (some p)).exhaustion = (s (some p₀)).exhaustion := by
    change (SamplerRequest.prime t v (some p)).sampler.exhaustion =
      (SamplerRequest.prime t v (some p₀)).sampler.exhaustion
    rw [exhaustion_eq, exhaustion_eq, successProb_prime_eq t v (by omega),
      successProb_prime_eq t v (by omega)]
    have hp₀' : p₀ ∈ intervalPrimes t := hp₀
    rw [show (primeChoices t (some p)).card = (intervalPrimes t).card - 1 from
        Finset.card_erase_of_mem hp,
      show (primeChoices t (some p₀)).card = (intervalPrimes t).card - 1 from
        Finset.card_erase_of_mem hp₀']
    rfl
  have hw (p q : ℕ) : C (some (p, q)) = w * E (some (p, q)) := by
    change ProbComp.eval (cappedRun SamplerRequest.sampler (drawModulus t v)) (some (p, q)) =
      w * exactRun SamplerRequest.sampler (drawModulus t v) (some (p, q))
    rw [eval_cappedRun, exactRun, evalWith_drawModulus_some, evalWith_drawModulus_some]
    change ProbComp.eval (s none).run (some p) * ProbComp.eval (s (some p)).run (some q) =
      w * ((s none).exact (some p) * (s (some p)).exact (some q))
    rw [eval_run_some _ (hs none), eval_run_some _ (hs (some p))]
    by_cases hp : p ∈ intervalPrimes t
    · rw [heq p hp]
      dsimp only [w]
      ring
    · have hp0 : (s none).exact (some p) = 0 := by
        change (SamplerRequest.prime t v none).sampler.exact (some p) = 0
        rw [(exact_prime t v ht hc none).2 p, ite_eq_right (show p ∉ primeChoices t none from hp)]
      simp [hp0]
  have hnorm : C.toOuterMeasure ({none} : Set (Option (ℕ × ℕ)))ᶜ =
      w * E.toOuterMeasure ({none} : Set (Option (ℕ × ℕ)))ᶜ := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun o => ?_
    rcases o with _ | ⟨p, q⟩
    · simp
    · simp [hw p q]
  have hE : E = (dcrModulusLaw t).map fun d => some d.val := exact_drawModulus t v ht hc
  have hnone : E none = 0 := by rw [hE, PMF.map_apply]; simp
  have htotal : E.toOuterMeasure ({none} : Set (Option (ℕ × ℕ)))ᶜ = 1 := by
    rw [PMF.toOuterMeasure_compl, PMF.toOuterMeasure_apply_singleton, hnone, tsub_zero]
  rw [htotal, mul_one, PMF.toOuterMeasure_compl, PMF.toOuterMeasure_apply_singleton] at hnorm
  have hEpoint : E (some pq) = ((dcrModulusLaw t).map Subtype.val) pq := by
    rw [hE, show (fun d : BalancedModulus.Desc => some d.val) = some ∘ Subtype.val from rfl,
      ← PMF.map_comp]
    exact Cslib.Probability.PMF.map_apply_eq_of_unique _ rfl (fun _ _ h => Option.some.inj h)
  change C (some pq) = (1 - C none) * _
  rw [show C (some pq) = w * E (some pq) from hw pq.1 pq.2, hEpoint, ← hnorm]

end LevelledHE.Lib.Samplers

end
