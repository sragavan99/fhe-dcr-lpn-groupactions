module

public import LevelledHE.Defs.SE.SamplerInstances
public import CslibFrontier.Probability.PMF.Option
public import CslibFrontier.Probability.Option
public import CslibFrontier.Probability.PMF.Pointwise
public import CslibFrontier.Probability.PMF.UniformSubset

@[expose] public section

namespace LevelledHE.Lib.SEParams

open SE Cslib Cslib.Probability
open scoped ENNReal

/-- Independent prime calls give the product of the individual atom masses on distinct pairs. -/
theorem drawPrimePair_some (sample : ProbComp (Option ℕ)) (p q : ℕ) :
    ProbComp.eval (drawPrimePair sample) (some (p, q)) =
      if p ≠ q then ProbComp.eval sample (some p) * ProbComp.eval sample (some q) else 0 := by
  classical
  unfold drawPrimePair
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  let μ := ProbComp.eval sample
  by_cases hpq : p = q
  · rw [ite_eq_right (not_not.mpr hpq)]
    apply PMF.bind_apply_eq_zero_of_forall_eq_zero
    intro a _
    apply PMF.bind_apply_eq_zero_of_forall_eq_zero
    intro b _
    cases a with
    | none => simp [distinctPrimePair, PMF.pure_apply]
    | some a =>
      cases b with
      | none => simp [distinctPrimePair, PMF.pure_apply]
      | some b =>
        by_cases h : a = b
        · simp [distinctPrimePair, h, PMF.pure_apply]
        · have hne : (p, q) ≠ (a, b) := by
            intro he
            exact h ((congrArg Prod.fst he).symm.trans (hpq.trans (congrArg Prod.snd he)))
          simp [distinctPrimePair, h, PMF.pure_apply, hne]
  · rw [ite_eq_left hpq]
    let next (a : Option ℕ) : PMF (Option (ℕ × ℕ)) :=
      μ.bind fun b => PMF.pure (distinctPrimePair a b)
    change μ.bind next (some (p, q)) = μ (some p) * μ (some q)
    have hnext (a : Option ℕ) :
        next a (some (p, q)) = if a = some p then μ (some q) else 0 := by
      dsimp only [next]
      change μ.map (distinctPrimePair a) (some (p, q)) = _
      by_cases ha : a = some p
      · subst a
        rw [ite_eq_left rfl]
        apply PMF.map_apply_eq_of_unique μ
        · simp [distinctPrimePair, hpq]
        · intro o _ ho
          cases o with
          | none => simp [distinctPrimePair] at ho
          | some z => by_cases h : p = z <;> simp_all [distinctPrimePair]
      · rw [ite_eq_right ha]
        apply PMF.map_apply_eq_zero_of_forall_ne μ
        intro o _
        cases a with
        | none => simp [distinctPrimePair]
        | some a =>
          cases o with
          | none => simp [distinctPrimePair]
          | some z => by_cases h : a = z <;> simp_all [distinctPrimePair]
    rw [PMF.bind_apply_eq_of_unique μ (a₀ := some p)
      (fun a _ ha => (hnext a).trans (ite_eq_right ha)), hnext, ite_eq_left rfl]

/-- A successful distinct pair retains both single-run support facts. -/
theorem drawModulus_support {P : PrimeSampler} {t : ℕ} (ht : 3 ≤ t) {p q : ℕ}
    (h : some (p, q) ∈ (ProbComp.eval (SE.drawModulus P t)).support) :
    IsBitPrime t p ∧ IsBitPrime t q ∧ p ≠ q ∧ IsModulus t (p * q) := by
  rw [PMF.mem_support_iff, SE.drawModulus, drawPrimePair_some] at h
  have hpq : p ≠ q := fun he => h (ite_eq_right (show ¬p ≠ q from fun hne => hne he))
  rw [ite_eq_left hpq, mul_ne_zero_iff] at h
  have hp := P.validOutputs t ht p ((PMF.mem_support_iff _ _).mpr h.1)
  have hq := P.validOutputs t ht q ((PMF.mem_support_iff _ _).mpr h.2)
  exact ⟨hp, hq, hpq, p, q, hp.1, hq.1, hpq, hp.2.1, hp.2.2, hq.2.1, hq.2.2, rfl⟩

/-- The failure atom is bounded by the two single failures and the largest successful atom. -/
theorem drawModulus_failure_le (P : PrimeSampler) {t : ℕ} (ht : t ∈ P.lengths) :
    (ProbComp.eval (SE.drawModulus P t) none).toReal ≤ P.dummyBound t := by
  classical
  let μ := ProbComp.eval (P.run t)
  let q := μ none
  let e := ENNReal.ofReal (P.epsilon t)
  have hd : 0 ≤ P.delta t := ENNReal.toReal_nonneg.trans (P.failure_le t ht)
  have he : 0 ≤ P.epsilon t := ENNReal.toReal_nonneg.trans (P.atom_le t ht 2 Nat.prime_two)
  have hatom (a : ℕ) : μ (some a) ≤ e := by
    by_cases ha : some a ∈ μ.support
    · exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) he).mpr
        (P.atom_le t ht _ (P.validOutputs t (P.lengths_ge t ht) a ha).1)
    · rw [(PMF.apply_eq_zero_iff _ _).mpr ha]
      exact bot_le
  have htotal := μ.tsum_coe
  rw [tsum_option_eq] at htotal
  have hs : (∑' a, μ (some a)) ≤ 1 := by
    rw [← htotal]
    exact le_add_self
  have hfail : ProbComp.eval (SE.drawModulus P t) none ≤ q + (q + e) := by
    unfold SE.drawModulus drawPrimePair
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    change (μ.bind fun a => μ.bind fun b => PMF.pure (distinctPrimePair a b)) none ≤ _
    rw [PMF.bind_apply, tsum_option_eq]
    have hnone : (μ.bind fun b => PMF.pure (distinctPrimePair none b)) none = 1 := by
      change (μ.bind fun _ => PMF.pure none) none = 1
      rw [PMF.bind_const, PMF.pure_apply_self]
    rw [hnone, mul_one]
    apply add_le_add_right
    calc
      _ ≤ ∑' a, μ (some a) * (q + e) := by
        apply tsum_le_tsum
        intro a
        apply mul_le_mul_right
        rw [PMF.bind_apply, tsum_option_eq]
        have hsome : (∑' b : ℕ, μ (some b) *
            (PMF.pure (distinctPrimePair (some a) (some b))) none) = μ (some a) := by
          rw [tsum_eq_single a]
          · simp [distinctPrimePair]
          · intro b hb
            simp [distinctPrimePair, Ne.symm hb]
        rw [hsome]
        rw [show distinctPrimePair (some a) none = none from rfl, PMF.pure_apply_self, mul_one]
        exact add_le_add_right (hatom a) q
      _ = (∑' a, μ (some a)) * (q + e) := by rw [ENNReal.tsum_mul_right]
      _ ≤ 1 * (q + e) := mul_le_mul_left hs _
      _ = q + e := one_mul _
  have hq : q ≠ ⊤ := PMF.apply_ne_top _ _
  have heTop : e ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsumTop := ENNReal.add_ne_top.mpr ⟨hq, ENNReal.add_ne_top.mpr ⟨hq, heTop⟩⟩
  have hre := ENNReal.toReal_mono hsumTop hfail
  rw [ENNReal.toReal_add hq (ENNReal.add_ne_top.mpr ⟨hq, heTop⟩),
    ENNReal.toReal_add hq heTop, ENNReal.toReal_ofReal he] at hre
  exact hre.trans (by
    have h := P.failure_le t ht
    change q.toReal ≤ P.delta t at h
    unfold PrimeSampler.dummyBound
    linarith)

/-- Taking two independent calls produces a genuinely successful pair at each supported length. -/
theorem drawModulus_none_lt_one (P : PrimeSampler) {t : ℕ} (ht : t ∈ P.lengths) :
    ProbComp.eval (SE.drawModulus P t) none < 1 := by
  apply (ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ _) (by norm_num)).mp
  rw [ENNReal.toReal_one]
  exact (drawModulus_failure_le P ht).trans_lt (P.bound_lt_one t ht)

/-- Conditioning the two draws discards the failure atom and rescales every successful atom. -/
theorem modulusLaw_factorization (P : PrimeSampler) {t : ℕ} (ht : t ∈ P.lengths) :
    P.modulusLaw t none = 0 ∧
    ∀ pq : ℕ × ℕ, ProbComp.eval (SE.drawModulus P t) (some pq) =
      (1 - ProbComp.eval (SE.drawModulus P t) none) * P.modulusLaw t (some pq) := by
  obtain ⟨pq, hpq⟩ := PMF.exists_some_ne_zero_of_none_lt_one _ (drawModulus_none_lt_one P ht)
  have hgood : ∃ o ∈ ({o : Option (ℕ × ℕ) | o.isSome = true} : Set _),
      o ∈ (ProbComp.eval (SE.drawModulus P t)).support := ⟨some pq, rfl, hpq⟩
  rw [PrimeSampler.modulusLaw, OracleComp.totalConditionedSome_of_exists _ hgood]
  constructor
  · simp [OracleComp.conditionedSome, PMF.filter_apply]
  · intro a
    simpa only [OracleComp.eval_retrySome_some, Finset.range_one, Finset.sum_singleton,
      pow_zero, pow_one, mul_one] using
      OracleComp.eval_retrySome_some_eq_conditioned (SE.drawModulus P t) hgood 1 a

/-- The capped prime failure budget also bounds the change caused by conditioning. -/
theorem closeTo_drawModulus_modulusLaw (P : PrimeSampler) {t : ℕ} (ht : t ∈ P.lengths) :
    CloseTo (ProbComp.eval (SE.drawModulus P t)) (P.modulusLaw t)
      (ENNReal.ofReal (P.dummyBound t)) := by
  have h := (modulusLaw_factorization P ht).2
  have hc : CloseTo (ProbComp.eval (SE.drawModulus P t)) (P.modulusLaw t)
      (ProbComp.eval (SE.drawModulus P t) none) := by
    apply CloseTo.of_one_sub_mul_le
    intro o
    cases o with
    | none => simp [(modulusLaw_factorization P ht).1]
    | some pq => exact (h pq).ge
  exact hc.mono ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _)
    (ENNReal.toReal_nonneg.trans (drawModulus_failure_le P ht))).mpr
      (drawModulus_failure_le P ht))

/-- The conditioned pair law is uniform whenever the successful single-run law is. -/
theorem modulusLaw_distinct_uniform (P : PrimeSampler) {t : ℕ} (ht : t ∈ P.lengths)
    {S : Finset ℕ} (hS : SuccessfulPrimesUniform (P.run t) S) :
    OrderedDistinctPrimesUniform (P.modulusLaw t) S := by
  classical
  obtain ⟨hnone, hsome⟩ := modulusLaw_factorization P ht
  let μ := ProbComp.eval (P.run t)
  let q := 1 - ProbComp.eval (SE.drawModulus P t) none
  let a := (1 - μ none) * (S.card : ℝ≥0∞)⁻¹
  let T := (S ×ˢ S).filter (fun pq : ℕ × ℕ => pq.1 ≠ pq.2)
  have hq0 : q ≠ 0 := (tsub_pos_of_lt (drawModulus_none_lt_one P ht)).ne'
  have hqT : q ≠ ⊤ := ne_top_of_le_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) tsub_le_self
  have happ (pq : ℕ × ℕ) :
      P.modulusLaw t (some pq) = if pq ∈ T then q⁻¹ * (a * a) else 0 := by
    have hh := hsome pq
    rw [SE.drawModulus, drawPrimePair_some, hS.2.2, hS.2.2] at hh
    change _ = q * P.modulusLaw t (some pq) at hh
    rw [← mul_one (P.modulusLaw t (some pq)), ← ENNReal.inv_mul_cancel hq0 hqT,
      mul_comm _ (q⁻¹ * q), mul_assoc, ← hh]
    by_cases hmem : pq ∈ T
    · have h := Finset.mem_filter.mp hmem
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp h.1
      rw [ite_eq_left hmem, ite_eq_left h.2, ite_eq_left hp, ite_eq_left hq]
    · simp only [T, Finset.mem_filter, Finset.mem_product, not_and] at hmem
      by_cases hp : pq.1 ∈ S <;> by_cases hq : pq.2 ∈ S <;>
        simp [T, hp, hq, hmem]
  let U : Finset (Option (ℕ × ℕ)) := T.image some
  have hU : U.Nonempty := by
    obtain ⟨pq, hpq⟩ := PMF.exists_some_ne_zero_of_none_lt_one (P.modulusLaw t)
      (by rw [hnone]; norm_num)
    by_contra h
    apply hpq
    rw [happ, ite_eq_right]
    exact fun hpqT => h ⟨some pq, Finset.mem_image.mpr ⟨pq, hpqT, rfl⟩⟩
  have hc (o : Option (ℕ × ℕ)) : P.modulusLaw t o = if o ∈ U then q⁻¹ * (a * a) else 0 := by
    cases o with
    | none => simp [U, hnone]
    | some pq => simpa [U] using happ pq
  have hconst := PMF.pmf_eq_uniformOfFinset_of_ite_const hU hc
  refine ⟨hnone, fun pq => ?_⟩
  rw [hconst, PMF.uniformOfFinset_apply]
  simp only [U, Finset.card_image_of_injective _ (Option.some_injective _), Finset.mem_image,
    Option.some.injEq, exists_eq_right]
  rfl

end LevelledHE.Lib.SEParams

end
