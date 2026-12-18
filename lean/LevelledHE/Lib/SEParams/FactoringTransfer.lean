module

public import LevelledHE.Lib.SEParams.FactoringPointwise
public import LevelledHE.Proofs.rem_se_cycle_range
public import LevelledHE.Lib.Efficiency.SizeBounds
public import LevelledHE.Lib.Reductions.Paillier
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

@[expose] public section

namespace LevelledHE.Lib.SEParams

open SE Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Filter Asymptotics
open scoped NNReal

/-- If supported lengths have arbitrarily late gaps, the membership clause fails. -/
theorem not_seddh_of_length_gaps (P : PrimeSampler)
    (h : ∀ cutoff, ∃ ell ≥ cutoff, 1 ≤ ell ∧ seT ell ∉ P.lengths)
    (eps : ℝ) : ¬ SEDDHAssumption P seT eps := by
  intro hA
  obtain ⟨D, _⟩ := Lib.SEInfra.exists_cycleCircuitInterpreter
  obtain ⟨ell₀, hcut⟩ := hA.2.2.2 D
  obtain ⟨ell, he, _, hmiss⟩ := h ell₀
  exact hmiss (hcut ell he).1

/-- The canonical prime-length function grows at most polynomially in the exponent length. -/
theorem polynomial_seT : PolynomiallyBounded seT := by
  have hpoly : PolynomiallyBounded (fun n : ℕ => 3 + n ^ 8) := by fun_prop
  apply hpoly.mono_of_le
  intro n
  have hroot : Nat.nthRoot 3 (n ^ 2) ≤ n ^ 2 :=
    (Nat.le_self_pow (by decide) _).trans (Nat.pow_nthRoot_le (Or.inl (by decide)))
  unfold seT
  apply max_le
  · exact Nat.le_add_right _ _
  · apply le_trans (Nat.pow_le_pow_left hroot 4)
    rw [← pow_mul]
    exact Nat.le_add_left _ _

/-- Fourth-power coverage gives all sufficiently large canonical DDH lengths. -/
theorem seddh_defined_eventually (P : PrimeSampler) (h : ∃ t₁, P.CoversFourthPowersFrom t₁) :
    ∀ᶠ ell : ℕ in atTop, 1 ≤ ell ∧ seT ell ∈ P.lengths := by
  obtain ⟨t₁, ht₁⟩ := h
  let v := max t₁ 2
  filter_upwards [eventually_ge_atTop (v ^ 3)] with ell h
  have hv : 2 ≤ v := le_max_right _ _
  have he1 : 1 ≤ ell := (Nat.pow_pos (by omega : 0 < v)).trans_le h
  have hroot : v ≤ Nat.nthRoot 3 (ell ^ 2) :=
    (Nat.le_nthRoot_iff (by decide)).mpr (h.trans (Nat.le_self_pow (by decide) _))
  have ht : t₁ ≤ Nat.nthRoot 3 (ell ^ 2) ^ 4 := by
    exact ((le_max_left _ _).trans hroot).trans (Nat.le_self_pow (by decide) _)
  have h3 : 3 ≤ Nat.nthRoot 3 (ell ^ 2) ^ 4 :=
    (by decide : 3 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left (hv.trans hroot) _)
  exact ⟨he1, by simpa only [seT, max_eq_right h3] using ht₁ _ ht⟩

/-- A polynomial size bound fits strictly below the short-exponent hardness budget eventually. -/
theorem polynomial_eventually_lt_seddhBudget {f : ℕ → ℕ} (hf : PolynomiallyBounded f)
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ ell : ℕ in atTop, (f ell : ℝ) < (2 : ℝ) ^ seddhExponent eps ell := by
  obtain ⟨c, k, hck⟩ := polynomiallyBounded_iff_le.mp hf
  let b := Nat.clog 2 (c * 2 ^ k)
  let C : ℝ := (b : ℝ) + k
  have hsmall := ((Lib.Params.isLittleO_logb_pow_rpow heps 1).const_mul_left C).comp_tendsto
    tendsto_natCast_atTop_atTop
  filter_upwards [hsmall.bound (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 2]
    with ell hlt hell
  have hellR : (2 : ℝ) ≤ ell := by exact_mod_cast hell
  have hellPos : (0 : ℝ) < ell := by linarith
  have hlog : 1 ≤ Real.logb 2 (ell : ℝ) := by
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) hellPos).mpr hellR
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  have hbudget : C * Real.logb 2 (ell : ℝ) < seddhExponent eps ell := by
    have hpos : 0 < seddhExponent eps ell := Real.rpow_pos_of_pos hellPos _
    change ‖C * Real.logb 2 (ell : ℝ) ^ 1‖ ≤ (1 / 2 : ℝ) * ‖seddhExponent eps ell‖ at hlt
    rw [pow_one, Real.norm_of_nonneg hpos.le] at hlt
    exact (le_abs_self _).trans_lt (hlt.trans_lt (by linarith only [hpos]))
  have hc : c * 2 ^ k ≤ 2 ^ b := Nat.le_pow_clog (by decide) _
  have hNat : f ell ≤ 2 ^ b * ell ^ k := by
    calc
      _ ≤ c * (ell + 1) ^ k := hck _
      _ ≤ c * (2 * ell) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := by rw [mul_pow, ← mul_assoc]; exact Nat.mul_le_mul_right _ hc
  have hReal : (f ell : ℝ) ≤ (2 : ℝ) ^ (b : ℝ) * (ell : ℝ) ^ k := by
    rw [Real.rpow_natCast]
    exact_mod_cast hNat
  have he : (ell : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 ell) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hellPos,
      Real.rpow_natCast]
  rw [he, ← Real.rpow_add (by norm_num)] at hReal
  apply hReal.trans_lt
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  exact (show (b : ℝ) + k * Real.logb 2 ell ≤ C * Real.logb 2 ell from by
    dsimp only [C]
    nlinarith only [mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ b by positivity)]).trans_lt hbudget

/-- A recovered modulus gives at least half its success probability as distinguishing advantage. -/
theorem half_le_factoring_multiplier {t : ℕ} (ht : 3 ≤ t) :
    (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ (2 - 2 * (t : ℝ)) := by
  rw [← factoring_advantage_multiplier (by omega : 1 ≤ t)]
  have hn : 2 ≤ Nstar t := by
    unfold Nstar
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ 2 * t - 2 by omega)
  have hnR : (2 : ℝ) ≤ Nstar t := by exact_mod_cast hn
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hnR
  linarith

/-- The fixed D1 interpreter turns arbitrarily late polynomial-size factoring into a DDH
contradiction. The advice may depend on the selected exponent length. -/
theorem not_seddh_of_factoring (P : PrimeSampler)
    (F : (ell : ℕ) → ModulusFactoringCircuit (seT ell))
    (hF : ∃ B : Polynomial ℕ, ∀ ell, 4 * seT ell + (F ell).size ≤ B.eval (seT ell))
    (h : ∃ c : ℕ, ∀ cutoff, ∃ ell ≥ cutoff, (1 ≤ ell ∧ seT ell ∈ P.lengths) ∧
      1 / (ell : ℝ) ^ c ≤ (factoringCircuitSuccess P (seT ell) (F ell) : ℝ))
    (eps : ℝ) (heps : 0 < eps) (_ : eps < 1) : ¬ SEDDHAssumption P seT eps := by
  obtain ⟨B, hB⟩ := hF
  obtain ⟨c, hc⟩ := h
  obtain ⟨overhead, hDDH, _⟩ := exists_factoring_testers
  obtain ⟨D, hD⟩ := Lib.SEInfra.exists_cycleCircuitInterpreter
  intro hA
  obtain ⟨ell₀, hell₀⟩ := hA.2.2.2 D
  let R (ell : ℕ) :=
    (2 ^ 12 + 1) + ell + 20 * seT ell + B.eval (seT ell) + overhead.eval (seT ell)
  have hR : PolynomiallyBounded R := by
    have hI : PolynomiallyBounded (fun n : ℕ => n) := PolynomiallyBounded.id
    exact (((((PolynomiallyBounded.const _).add hI).add
      ((PolynomiallyBounded.const 20).mul polynomial_seT)).add
      ((PolynomiallyBounded.polynomial_eval B).comp polynomial_seT)).add
      ((PolynomiallyBounded.polynomial_eval overhead).comp polynomial_seT))
  have hCost := polynomial_eventually_lt_seddhBudget (hR.pow 128) heps
  have hInv := polynomial_eventually_lt_seddhBudget
    ((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.pow c)) heps
  obtain ⟨cut, hcut⟩ := eventually_atTop.mp (hCost.and (hInv.and (eventually_ge_atTop ell₀)))
  obtain ⟨ell, hlarge, ⟨hell, ht⟩, hsucc⟩ := hc cut
  obtain ⟨hcost, hinv, hell₀'⟩ := hcut ell hlarge
  obtain ⟨A, hsize, _, hadv⟩ := hDDH P ell ht (F ell)
  have hRlo : 2 ^ 12 ≤ R ell := by unfold R; omega
  have hRsize : 1 + ell + 20 * seT ell + A.size ≤ R ell := by
    have h := hB ell
    dsimp only [R]
    omega
  obtain ⟨advice, hadvice, heval⟩ := hD ell (20 * seT ell) (R ell) A hRlo
    (hRsize.trans ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by decide))))
  have hSize : D.SizeAtMostOn ell advice ((seddhReal P seT ell).support ∪ (seddhRandom P seT ell).support)
      ((2 : ℝ) ^ seddhExponent eps ell) := by
    exact ⟨hadvice.1.trans hcost.le,
      fun w hw => (hadvice.2 w (seddh_support_width hw)).trans hcost.le⟩
  have hAdv := (hell₀ ell hell₀').2 hell advice hSize
  change (wordAdvantage (seddhReal P seT ell) (seddhRandom P seT ell)
    (D.atSize ell advice) : ℝ) ≤ _ at hAdv
  rw [Lib.SECycle.wordAdvantage_congr (fun w hw => heval w (seddh_support_width hw))] at hAdv
  have hhalf := half_le_factoring_multiplier (P.lengths_ge _ ht)
  have hnonneg : 0 ≤ (factoringCircuitSuccess P (seT ell) (F ell) : ℝ) := by positivity
  have hbound := (mul_le_mul_of_nonneg_left hhalf hnonneg).trans (hadv.trans hAdv)
  have hellPos : (0 : ℝ) < ell := by exact_mod_cast hell
  have hsmall : (2 : ℝ) ^ (-seddhExponent eps ell) < 1 / (2 * (ell : ℝ) ^ c) := by
    rw [Real.rpow_neg (by norm_num), ← one_div]
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast hinv
  have hlarge : (1 : ℝ) / (2 * (ell : ℝ) ^ c) ≤
      (factoringCircuitSuccess P (seT ell) (F ell) : ℝ) * (1 / 2) := by
    rw [mul_comm (2 : ℝ), ← div_div, div_eq_mul_inv (1 / (ell : ℝ) ^ c), one_div]
    simpa only [one_div] using
      mul_le_mul_of_nonneg_right hsucc (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  exact (not_lt_of_ge (hlarge.trans hbound)) hsmall

/-- The cycle implication follows from the general factoring range lemma after composing the
polynomial in the prime length with the canonical parameters. -/
theorem not_cycle_of_factoring (P : PrimeSampler)
    (F : (lam : ℕ) → ModulusFactoringCircuit (SE.params lam).t)
    (hF : ∃ B : Polynomial ℕ, ∀ n, 4 * (SE.params n).t + (F n).size ≤ B.eval (SE.params n).t)
    (h : ¬ Negligible (fun lam => open Classical in
      if KeyCycleDefined P lam then factoringCircuitSuccess P (SE.params lam).t (F lam) else 0)) :
    ¬ KeyCycleAssumption P := by
  obtain ⟨B, hB⟩ := hF
  have ht : PolynomiallyBounded (fun lam => (SE.params lam).t) :=
    Lib.Efficiency.polynomiallyBounded_logLam.pow 4
  have hpoly := ((PolynomiallyBounded.polynomial_eval B).comp ht).mono_of_le hB
  exact (rem_se_cycle_range.2.1 P F hpoly).1 h

/-- Constant factoring success at each game length contradicts both assumptions under
fourth-power coverage. Identity wiring fills the family outside the supported lengths. -/
theorem not_assumptions_of_factoring_coverage (P : PrimeSampler)
    (hF : ∃ size : Polynomial ℕ, ∀ t : ℕ,
      ((∃ ell, (1 ≤ ell ∧ seT ell ∈ P.lengths) ∧ seT ell = t) ∨
        (∃ lam, KeyCycleDefined P lam ∧ (SE.params lam).t = t)) →
      ∃ F : ModulusFactoringCircuit t,
        4 * t + F.size ≤ size.eval t ∧ 1 / 2 ≤ factoringCircuitSuccess P t F)
    (hcov : ∃ t₁, P.CoversFourthPowersFrom t₁) :
    (∀ eps : ℝ, 0 < eps → eps < 1 → ¬ SEDDHAssumption P seT eps) ∧ ¬ KeyCycleAssumption P := by
  classical
  let gameLength (t : ℕ) : Prop :=
    (∃ ell, (1 ≤ ell ∧ seT ell ∈ P.lengths) ∧ seT ell = t) ∨
      (∃ lam, KeyCycleDefined P lam ∧ (SE.params lam).t = t)
  obtain ⟨size, hSize⟩ := hF
  have hchoose (t : ℕ) (ht : gameLength t) := hSize t ht
  choose F hsize hsuccess using hchoose
  let circuit (t : ℕ) : ModulusFactoringCircuit t :=
    if ht : gameLength t then F t ht else Circuit.wiring Boolean.signature id
  have hBudget (t : ℕ) : 4 * t + (circuit t).size ≤
      (size + Polynomial.C 4 * Polynomial.X).eval t := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, circuit]
    split
    · exact (hsize t ‹_›).trans (Nat.le_add_right _ _)
    · simp only [Circuit.size_wiring, Nat.add_zero]
      exact Nat.le_add_left _ _
  have hHalf (t : ℕ) (ht : gameLength t) : 1 / 2 ≤ factoringCircuitSuccess P t (circuit t) := by
    simpa only [circuit, dite_eq_left ht] using hsuccess t ht
  constructor
  · apply not_seddh_of_factoring P (fun ell => circuit (seT ell)) ⟨_, fun _ => hBudget _⟩
    refine ⟨1, fun cutoff => ?_⟩
    obtain ⟨ell, hlarge, hdom, htwo⟩ :=
      ((eventually_ge_atTop cutoff).and ((seddh_defined_eventually P hcov).and
        (eventually_ge_atTop (2 : ℕ)))).exists
    refine ⟨ell, hlarge, hdom, ?_⟩
    have h := hHalf (seT ell) (Or.inl ⟨ell, hdom, rfl⟩)
    have h' : (1 : ℝ) / 2 ≤ (factoringCircuitSuccess P (seT ell) (circuit (seT ell)) : ℝ) := by
      exact_mod_cast h
    rw [pow_one]
    exact (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast htwo)).trans h'
  · apply not_cycle_of_factoring P (fun lam => circuit (SE.params lam).t) ⟨_, fun _ => hBudget _⟩
    intro hn
    obtain ⟨m, hm⟩ := (negligible_iff _).mp hn 0 (1 / 2) (by norm_num)
    obtain ⟨lam, hlam, hdom⟩ :=
      ((eventually_ge_atTop m).and (Lib.SECycle.keyCycleDefined_eventually P hcov)).exists
    have hlt := hm lam hlam
    rw [pow_zero, one_mul, ite_eq_left hdom] at hlt
    exact (not_lt_of_ge (hHalf (SE.params lam).t (Or.inr ⟨lam, hdom, rfl⟩))) hlt

/-- The canonical uniform sampler certifies every fourth power from 64. -/
theorem uniform_covers_fourth_powers (P : PrimeSampler) (h : P.IsUniform) :
    P.CoversFourthPowersFrom 64 := by
  intro v hv
  rw [h.2.1]
  refine ⟨v, ?_, rfl⟩
  by_contra! hv'
  have hsmall := Nat.pow_le_pow_left (show v ≤ 2 by omega) 4
  omega

end LevelledHE.Lib.SEParams

end
