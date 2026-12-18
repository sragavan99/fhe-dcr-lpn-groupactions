module

public import LevelledHE.Lib.SEParams.PrimePair
public import LevelledHE.Lib.SECycle.FactoringLaw
public import CslibFrontier.Probability.PMF.Filter
public import CslibFrontier.Probability.PMF.Union
public import CslibFrontier.Probability.PMF.EventCalculus
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Crypto.Game.Eval

@[expose] public section

namespace LevelledHE.Lib.SEParams

open SE Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-- Conditioning on a distinct successful draw gives a modulus containing `z`
with probability at least the single-run mass of `z` (`rem:se-sampler-scope`). -/
theorem atom_le_modulus_dvd (P : PrimeSampler) (t z : ℕ) (ht : t ∈ P.lengths) :
    (ProbComp.eval (P.run t) (some z)).toReal ≤
      ((P.modulusLaw t).toOuterMeasure
        {o | ∃ pq : ℕ × ℕ, o = some pq ∧ z ∣ pq.1 * pq.2}).toReal := by
  classical
  let μ := ProbComp.eval (P.run t)
  let draw := ProbComp.eval (SE.drawModulus P t)
  let joint := μ.bind fun a => μ.map (a, ·)
  let pick (ab : Option ℕ × Option ℕ) := distinctPrimePair ab.1 ab.2
  let A : Set (Option ℕ) := {some z}
  let R : Set (Option ℕ) := {o | ∃ a : ℕ, o = some a ∧ a ≠ z}
  let G : Set (Option (ℕ × ℕ)) := {o | o.isSome = true}
  let E : Set (Option (ℕ × ℕ)) := {o | ∃ pq : ℕ × ℕ, o = some pq ∧ z ∣ pq.1 * pq.2}
  let a := μ (some z)
  let r := μ.toOuterMeasure R
  let q := draw.toOuterMeasure G
  let e := (P.modulusLaw t).toOuterMeasure E
  have hdraw : draw = joint.map pick := by
    simp only [draw, joint, SE.drawModulus, drawPrimePair, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.map_comp]
    rfl
  have hG : G = ({none} : Set (Option (ℕ × ℕ)))ᶜ := by
    ext o
    cases o <;> simp [G]
  have hq0 : q ≠ 0 := by
    dsimp only [q]
    rw [hG, Probability.PMF.toOuterMeasure_compl, PMF.toOuterMeasure_apply_singleton]
    exact (tsub_pos_of_lt (drawModulus_none_lt_one P ht)).ne'
  have hE : E ⊆ G := by
    rintro o ⟨pq, rfl, _⟩
    rfl
  have hprob : e * q = draw.toOuterMeasure E := by
    obtain ⟨pq, hpq⟩ := Probability.PMF.exists_some_ne_zero_of_none_lt_one _
      (drawModulus_none_lt_one P ht)
    have hgood : ∃ o ∈ G, o ∈ draw.support := ⟨some pq, rfl, hpq⟩
    dsimp only [e, q]
    rw [PrimeSampler.modulusLaw, OracleComp.totalConditionedSome_of_exists _ hgood]
    change (draw.filter G hgood).toOuterMeasure E * draw.toOuterMeasure G = _
    rw [Probability.PMF.toOuterMeasure_filter_mul_eq_inter, Set.inter_eq_right.mpr hE]
  have hupper : q ≤ r + r := by
    dsimp only [q]
    rw [hdraw, PMF.toOuterMeasure_map_apply]
    calc
      _ ≤ joint.toOuterMeasure ((R ×ˢ Set.univ) ∪ (Set.univ ×ˢ R)) := by
        apply MeasureTheory.OuterMeasure.mono
        rintro ⟨p, b⟩ hp
        change (distinctPrimePair p b).isSome = true at hp
        cases p with
        | none => simp [distinctPrimePair] at hp
        | some p =>
          cases b with
          | none => simp [distinctPrimePair] at hp
          | some b =>
            by_cases h : p = z
            · subst p
              by_cases hb : b = z
              · subst b
                simp [distinctPrimePair] at hp
              · exact Or.inr ⟨Set.mem_univ _, b, rfl, hb⟩
            · exact Or.inl ⟨⟨p, rfl, h⟩, Set.mem_univ _⟩
      _ ≤ _ := by
        refine (MeasureTheory.measure_union_le _ _).trans_eq ?_
        dsimp only [joint]
        rw [Probability.PMF.toOuterMeasure_bind_pair_prod,
          Probability.PMF.toOuterMeasure_bind_pair_prod]
        have huniv := (PMF.toOuterMeasure_apply_eq_one_iff μ Set.univ).mpr
          (Set.subset_univ _)
        rw [huniv, mul_one, one_mul]
  have hlower : a * r + a * r ≤ draw.toOuterMeasure E := by
    rw [hdraw, PMF.toOuterMeasure_map_apply]
    have hdisj : Disjoint (A ×ˢ R) (R ×ˢ A) := by
      refine Set.disjoint_left.mpr ?_
      rintro ⟨p, b⟩ ⟨hp, _⟩ ⟨⟨j, hj, hne⟩, _⟩
      exact hne (Option.some.inj (hj.symm.trans hp))
    calc
      _ = joint.toOuterMeasure ((A ×ˢ R) ∪ (R ×ˢ A)) := by
        rw [Probability.PMF.toOuterMeasure_union_of_disjoint _ hdisj]
        simp only [joint, Probability.PMF.toOuterMeasure_bind_pair_prod, A,
          PMF.toOuterMeasure_apply_singleton, a, r]
        rw [mul_comm (μ.toOuterMeasure R)]
      _ ≤ _ := by
        apply MeasureTheory.OuterMeasure.mono
        rintro ⟨p, b⟩ (⟨hp, j, hb, hne⟩ | ⟨⟨j, hp, hne⟩, hb⟩)
        · change p = some z at hp
          change b = some j at hb
          subst p
          subst b
          exact ⟨(z, j), by simp [pick, distinctPrimePair, Ne.symm hne], dvd_mul_right z j⟩
        · change b = some z at hb
          change p = some j at hp
          subst p
          subst b
          exact ⟨(j, z), by simp [pick, distinctPrimePair, hne], dvd_mul_left z j⟩
  have hle : a * q ≤ e * q := calc
    _ ≤ a * (r + r) := mul_le_mul_right hupper _
    _ = a * r + a * r := mul_add _ _ _
    _ ≤ _ := hlower.trans_eq hprob.symm
  have hcancel := (ENNReal.mul_le_mul_iff_left hq0 (Probability.PMF.toOuterMeasure_ne_top _ _)).mp hle
  exact ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) hcancel

private def modulusValue : Option (ℕ × ℕ) → ℕ
  | some (p, q) => p * q
  | none => 1

private def factorsPass (t : ℕ) (F : ModulusFactoringCircuit t) (N : ℕ) : Bool :=
  let ab := factoringCircuitFactors t F N
  decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N)

private theorem factoringCircuitSuccess_eq_event (P : PrimeSampler) (t : ℕ)
    (F : ModulusFactoringCircuit t) :
    factoringCircuitSuccess P t F = ((P.modulusLaw t).toOuterMeasure
      {o | factorsPass t F (modulusValue o) = true}).toNNReal := by
  change _ = ((P.modulusLaw t).toOuterMeasure
    {o | (factorsPass t F ∘ modulusValue) o = true}).toNNReal
  rw [← Game.succProbability_map_eq_toOuterMeasure _ (factorsPass t F ∘ modulusValue),
    ← PMF.map_comp]
  simp only [factoringCircuitSuccess, modulusFactoringGame, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.map, Function.comp_def,
    factorsPass, modulusValue]
  rfl

/-- If the circuit outputs a proper divisor on the support, its quotient is greater
than one and the exact modulus factoring game accepts with probability one. -/
theorem factoringCircuitSuccess_eq_one_of_proper_divisor (P : PrimeSampler) (t : ℕ)
    (ht : t ∈ P.lengths) (F : ModulusFactoringCircuit t)
    (hF : ∀ p q, some (p, q) ∈ (P.modulusLaw t).support →
      let d := (factoringCircuitFactors t F (p * q)).1
      1 < d ∧ d < p * q ∧ d ∣ p * q) : factoringCircuitSuccess P t F = 1 := by
  rw [factoringCircuitSuccess_eq_event]
  suffices h : (P.modulusLaw t).toOuterMeasure
      {o | factorsPass t F (modulusValue o) = true} = 1 by rw [h, ENNReal.toNNReal_one]
  apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
  intro o ho
  obtain ⟨p, q, rfl, _⟩ := Lib.SECycle.modulusLaw_support P t ht ho
  obtain ⟨hd, hlt, hdvd⟩ := hF p q ho
  let d := (factoringCircuitFactors t F (p * q)).1
  have hprod : d * ((p * q) / d) = p * q := Nat.mul_div_cancel' hdvd
  have hquot : 1 < (p * q) / d := by
    by_contra! h
    have hbound := Nat.mul_le_mul_left d h
    rw [hprod, mul_one] at hbound
    exact (not_le_of_gt hlt) hbound
  change factorsPass t F (p * q) = true
  exact decide_eq_true (show 1 < d ∧ 1 < (p * q) / d ∧ d * ((p * q) / d) = p * q from
    ⟨hd, hquot, hprod⟩)

/-- Two shared constant gates hardwire a candidate prime. On every supported modulus
containing that prime, the decoded output and its quotient pass the factoring check. -/
theorem exists_atom_factoring_circuit :
    ∃ size : Polynomial ℕ, ∀ (P : PrimeSampler) (t z : ℕ), t ∈ P.lengths → z.Prime →
    ∃ F : ModulusFactoringCircuit t,
      4 * t + F.size ≤ size.eval t ∧
      (∀ N : ℕ, List.ofFn (F.eval Boolean.interpretation (BitString.ofList (4 * t)
          (writeBits (4 * t) N))) = writeBits (4 * t) z) ∧
      (ProbComp.eval (P.run t) (some z)).toReal ≤ (factoringCircuitSuccess P t F : ℝ) := by
  refine ⟨Polynomial.C 4 * Polynomial.X + Polynomial.C 2, fun P t z ht hz => ?_⟩
  let F : ModulusFactoringCircuit t := Boolean.substituteCircuit fun i => Sum.inr (z.testBit i)
  have hword (N : ℕ) : List.ofFn (F.eval Boolean.interpretation (BitString.ofList (4 * t)
      (writeBits (4 * t) N))) = writeBits (4 * t) z := by
    rw [show F = Boolean.substituteCircuit (fun i => Sum.inr (z.testBit i)) from rfl,
      Boolean.eval_substituteCircuit]
    rfl
  refine ⟨F, by simp [F], hword, ?_⟩
  by_cases hmass : (ProbComp.eval (P.run t)) (some z) = 0
  · simp [hmass]
  have hzWidth : z < 2 ^ (4 * t) :=
    (P.validOutputs t (P.lengths_ge _ ht) z ((PMF.mem_support_iff _ _).mpr hmass)).2.2.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hfactor (N : ℕ) : factoringCircuitFactors t F N = (z, N / z) := by
    simp only [factoringCircuitFactors, hword, Sanity.Levelled.natOfBits_writeBits hzWidth]
  rw [factoringCircuitSuccess_eq_event]
  refine (atom_le_modulus_dvd P t z ht).trans ?_
  apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
  apply PMF.toOuterMeasure_mono
  rintro o ⟨⟨⟨a, b⟩, rfl, hdvd⟩, hsupport⟩
  obtain ⟨p, q, hpq, hmod⟩ := Lib.SECycle.modulusLaw_support P t ht hsupport
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpq)
  obtain ⟨a', b', ha', hb', _, _, _, _, _, hab⟩ := hmod
  change factorsPass t F (a * b) = true
  dsimp only [factorsPass]
  rw [hfactor, hab, decide_eq_true_eq]
  rw [hab] at hdvd
  rcases hz.dvd_mul.mp hdvd with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hz ha').mp h
    subst a'
    simpa [Nat.mul_div_cancel_left b' hz.pos] using
      (show 1 < z ∧ 1 < b' from ⟨hz.one_lt, hb'.one_lt⟩)
  · have he := (Nat.prime_dvd_prime_iff_eq hz hb').mp h
    subst b'
    simpa [Nat.mul_div_cancel _ hz.pos, mul_comm z a'] using
      (show 1 < z ∧ 1 < a' from ⟨hz.one_lt, ha'.one_lt⟩)

end LevelledHE.Lib.SEParams

end
