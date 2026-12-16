module

public import LevelledHE.Sanity.Amplifier
public import LevelledHE.Statements.lem_support_test
public import LevelledHE.Statements.lem_syndrome
public import CslibFrontier.Probability.PMF.EventCalculus
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.ToReal
public import CslibFrontier.Probability.PMF.Marginal
public import CslibFrontier.Probability.Uniform

@[expose] public section

namespace LevelledHE.Lib.Amplification

open Cslib Cslib.Probability LevelledHE.Sanity.Amplifier LevelledHE.Sanity.Prefix
open scoped Matrix

variable {r d m n : ℕ} [Fact r.Prime]

/-- Exposing an independent finite input to a kernel gives the weighted sum of its event
probabilities. -/
theorem toOuterMeasure_bind_toReal_eq_sum {α β : Type} [Fintype α] (p : PMF α)
    (k : α → PMF β) (E : Set β) :
    Pr[p.bind k, E] = ∑ a, (p a).toReal * Pr[k a, E] := by
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro a _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)

private theorem toOuterMeasure_bind_le_bad_add_filter {α β χ : Type} [Fintype α] (p : PMF α)
    {good : Set α} (hn : ∃ a ∈ good, a ∈ p.support) (k : α → PMF β) (l : α → PMF χ)
    (E : Set β) (F : Set χ) (hle : ∀ a ∈ good, Pr[k a, E] ≤ Pr[l a, F]) :
    Pr[p.bind k, E] ≤ Pr[p, goodᶜ] + Pr[(p.filter good hn).bind l, F] := by
  classical
  rw [toOuterMeasure_bind_toReal_eq_sum, toOuterMeasure_bind_toReal_eq_sum,
    PMF.toOuterMeasure_toReal_eq_sum_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a ∈ good
  · have hmass : (p a).toReal ≤ ((p.filter good hn) a).toReal := by
      rw [PMF.filter_apply_toReal, ite_eq_left ha, le_div_iff₀ ((PMF.toOuterMeasure_toReal_pos_iff _ _).mpr hn)]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg
        (PMF.toOuterMeasure_toReal_le_one p good)
    rw [ite_eq_right (show a ∉ goodᶜ by simpa using ha), mul_zero, zero_add]
    exact mul_le_mul hmass (hle a ha) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · rw [ite_eq_left (show a ∈ goodᶜ from ha), mul_one]
    calc
      _ ≤ (p a).toReal := mul_le_of_le_one_right ENNReal.toReal_nonneg
        (PMF.toOuterMeasure_toReal_le_one (k a) E)
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Every multiplier in a supported trial draw is nonzero. -/
theorem trialDraw_ne_zero (hr : 2 ≤ r) (h : d ≤ m)
    {p : (Fin d ↪ Fin m) × (Fin d → ZMod r)} (hp : p ∈ (trialDraw r d m h).support) :
    ∀ i, p.2 i ≠ 0 := by
  intro i hi
  have hmass : trialDraw r d m h p ≠ 0 := (PMF.mem_support_iff _ _).mp hp
  rw [trialDraw_apply, Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [hi, uniformNonzero_apply_zero hr]), mul_zero] at hmass
  exact hmass rfl

/-- Distinct uniform rows scaled by fixed nonzero multipliers give a uniform trial matrix. -/
theorem uniform_map_trialMatrix (idx : Fin d ↪ Fin m) (ϖ : Fin d → ZMod r)
    (hϖ : ∀ i, ϖ i ≠ 0) :
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod r))).map
        (fun A => trialMatrix A idx ϖ) =
      PMF.uniformOfFintype (Matrix (Fin d) (Fin n) (ZMod r)) := by
  let scale : (Fin d → Fin n → ZMod r) ≃ (Fin d → Fin n → ZMod r) :=
    Equiv.piCongrRight fun i => Equiv.piCongrRight fun _ => Equiv.mulLeft₀ (ϖ i) (hϖ i)
  have heq : (fun A : Matrix (Fin m) (Fin n) (ZMod r) => trialMatrix A idx ϖ) =
      scale ∘ (fun A : Fin m → Fin n → ZMod r => A ∘ idx) := rfl
  rw [heq]
  change (PMF.uniformOfFintype (Fin m → Fin n → ZMod r)).map
      (scale ∘ (fun A : Fin m → Fin n → ZMod r => A ∘ idx)) =
    PMF.uniformOfFintype (Fin d → Fin n → ZMod r)
  rw [← PMF.map_comp, PMF.uniformOfFintype_map_comp idx.injective]
  exact PMF.uniformOfFintype_map_equiv scale

private theorem trialCandidate_planted_of_rank
    (A : Matrix (Fin d) (Fin n) (ZMod r)) (hA : A.rank = n)
    (s : Fin n → ZMod r) (f : Fin d → ZMod r) :
    trialCandidate A (A *ᵥ s + f) (some f) = some s := by
  have hk := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, hA, Module.finrank_pi, Fintype.card_fin] at hk
  have hker : Module.finrank (ZMod r) A.mulVecLin.ker = 0 := by omega
  have hinj : Function.Injective A.mulVec :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
  have hex : ∃ s', A *ᵥ s' = A *ᵥ s + f - f := ⟨s, (add_sub_cancel_right _ _).symm⟩
  simp only [trialCandidate, Option.bind]
  rw [dite_eq_left hex, Option.some.injEq]
  apply hinj
  exact hex.choose_spec.trans (add_sub_cancel_right _ _)

/-- The kernel of a planted trial once the scaled rows and noise word are fixed. -/
noncomputable def plantedTrial (r n : ℕ) [Fact r.Prime] (γ : ℝ)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) (κ : ℕ) (aStar : ℝ)
    (A : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)) (s : Fin n → ZMod r)
    (f : Fin (4 * n + 1) → ZMod r) : PMF (Option (Fin n → ZMod r)) :=
  if A.rank < n then PMF.pure none
  else
    (leftKernelBasisLaw r (3 * n + 1) A).bind fun G =>
      (supportTest T κ γ aStar G (G *ᵥ f)).map (trialCandidate A (A *ᵥ s + f))

theorem amplifierTrial_eq_bind_planted {γ : ℝ} (T : PrefixTest r (2 * n + 1) (4 * n + 1))
    (κ : ℕ) (aStar : ℝ) (A : Matrix (Fin m) (Fin n) (ZMod r)) (s : Fin n → ZMod r)
    (e : Fin m → ZMod r) (h : 4 * n + 1 ≤ m) :
    amplifierTrial r n m γ T κ A (A *ᵥ s + e) aStar =
      (trialDraw r (4 * n + 1) m h).bind fun p =>
        plantedTrial r n γ T κ aStar (trialMatrix A p.1 p.2) s (fun i => p.2 i * e (p.1 i)) := by
  simp only [amplifierTrial_planted, dite_eq_left h, plantedTrial, trialLabels_eq]

private theorem exists_full_rank (h : n ≤ d) :
    ∃ A : Matrix (Fin d) (Fin n) (ZMod r), A.rank = n := by
  let A : Matrix (Fin d) (Fin n) (ZMod r) :=
    Matrix.of fun i j => if i.val = j.val then 1 else 0
  have hA : A.submatrix (Fin.castLE h) id = (1 : Matrix (Fin n) (Fin n) (ZMod r)) := by
    ext i j
    simp [A, Matrix.one_apply, Fin.ext_iff]
  refine ⟨A, le_antisymm A.rank_le_width ?_⟩
  simpa only [hA, Matrix.rank_one, Fintype.card_fin] using
    A.rank_submatrix_le (Fin.castLE h) id

/-- Given a revealing and light word, a trial on uniform scaled rows fails only through rank
loss or failure of the syndrome support test. -/
theorem plantedTrial_failure_le (hsyndrome : Statements.lem_syndrome)
    (hsupport : Statements.lem_support_test) (hr2 : r ≠ 2) (hn : 1 ≤ n)
    {τ γ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) (hgap : γ ≤ gap T τ)
    (s : Fin n → ZMod r) (f : Fin (4 * n + 1) → ZMod r)
    (hrev : IsRevealing T γ f) (hlight : IsLight f) {κ : ℕ} (hκ : 1 ≤ κ)
    {aStar : ℝ} (href : |aStar - accStar T| ≤ γ / 16) :
    Pr[(PMF.uniformOfFintype (Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r))).bind
          (fun A => plantedTrial r n γ T κ aStar A s f), {c | c ≠ some s}] ≤
      (r : ℝ) ^ (-(3 * (n : ℤ))) +
        ((64 * ((4 * n + 1 : ℕ) : ℝ) * γ⁻¹ ^ 2 + 1) * (r : ℝ) ^ (-(n : ℤ)) +
          2 * ((4 * n + 1 : ℕ) : ℝ) * Real.exp (-((κ : ℝ) * γ ^ 2) / 128)) := by
  let uniform := PMF.uniformOfFintype (Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r))
  let good : Set (Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)) := {A | A.rank = n}
  let recover := fun G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r) => supportTest T κ γ aStar G (G *ᵥ f)
  have hex : ∃ A ∈ good, A ∈ uniform.support := by
    obtain ⟨A, hA⟩ := exists_full_rank (r := r) (n := n) (d := 4 * n + 1) (by omega)
    exact ⟨A, hA, PMF.mem_support_uniformOfFintype A⟩
  have hs := hsyndrome r n hn
  have hle (A) (hA : A ∈ good) :
      Pr[plantedTrial r n γ T κ aStar A s f, {c | c ≠ some s}] ≤
        Pr[(leftKernelBasisLaw r (3 * n + 1) A).bind recover, {c | c ≠ some f}] := by
    change A.rank = n at hA
    rw [plantedTrial, ite_eq_right (by omega : ¬ A.rank < n)]
    apply ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    apply tsum_le_tsum
    intro G
    refine mul_le_mul_right ?_ ((leftKernelBasisLaw r (3 * n + 1) A) G)
    rw [PMF.toOuterMeasure_map_apply]
    apply PMF.toOuterMeasure_mono
    intro c hc hcf
    subst c
    exact hc.1 (trialCandidate_planted_of_rank A hA s f)
  refine (toOuterMeasure_bind_le_bad_add_filter uniform hex _ _ _ _ hle).trans ?_
  have hgood : goodᶜ = {A | A.rank < n} := by
    ext A
    have := A.rank_le_width
    change (¬ A.rank = n) ↔ A.rank < n
    omega
  rw [hgood, ← uniformRankMatrix_eq_filter r (4 * n + 1) n n hex, ← PMF.bind_bind, hs.2.1.1]
  exact add_le_add hs.1 (hsupport r hr2 n τ hτ0 hτ1 T γ hγ0 hγ1 hgap f hrev hlight κ hκ aStar href)

/-- Keep the draw alongside its candidate so that the good-word event and the support-test
failure refer to the same trial. -/
noncomputable def trialWithDraw {m : ℕ} (h : 4 * n + 1 ≤ m) (γ : ℝ)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) (κ : ℕ) (aStar : ℝ)
    (A : Matrix (Fin m) (Fin n) (ZMod r)) (s : Fin n → ZMod r) (e : Fin m → ZMod r) :
    PMF (((Fin (4 * n + 1) ↪ Fin m) × (Fin (4 * n + 1) → ZMod r)) ×
      Option (Fin n → ZMod r)) :=
  (trialDraw r (4 * n + 1) m h).bind fun p =>
    (plantedTrial r n γ T κ aStar (trialMatrix A p.1 p.2) s (trialLabels e p.1 p.2)).map (p, ·)

theorem trialWithDraw_map_fst (h : 4 * n + 1 ≤ m) (γ : ℝ)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) (κ : ℕ) (aStar : ℝ)
    (A : Matrix (Fin m) (Fin n) (ZMod r)) (s : Fin n → ZMod r) (e : Fin m → ZMod r) :
    (trialWithDraw h γ T κ aStar A s e).map Prod.fst = trialDraw r (4 * n + 1) m h :=
  PMF.map_fst_bind_pair _ _

theorem trialWithDraw_map_snd (h : 4 * n + 1 ≤ m) (γ : ℝ)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) (κ : ℕ) (aStar : ℝ)
    (A : Matrix (Fin m) (Fin n) (ZMod r)) (s : Fin n → ZMod r) (e : Fin m → ZMod r) :
    (trialWithDraw h γ T κ aStar A s e).map Prod.snd =
      amplifierTrial r n m γ T κ A (A *ᵥ s + e) aStar := by
  rw [trialWithDraw, PMF.map_snd_bind_pair, amplifierTrial_eq_bind_planted T κ aStar A s e h]
  rfl

theorem revealing_trial_failure_le (hsyndrome : Statements.lem_syndrome)
    (hsupport : Statements.lem_support_test) (hr2 : r ≠ 2) (hn : 1 ≤ n)
    {τ γ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) (hgap : γ ≤ gap T τ)
    (s : Fin n → ZMod r) (e : Fin m → ZMod r) (h : 4 * n + 1 ≤ m) {κ : ℕ} (hκ : 1 ≤ κ)
    {aStar : ℝ} (href : |aStar - accStar T| ≤ γ / 16) :
    Pr[(PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod r))).bind
        (fun A => trialWithDraw h γ T κ aStar A s e),
      {x | (IsRevealing T γ (trialLabels e x.1.1 x.1.2) ∧
        IsLight (trialLabels e x.1.1 x.1.2)) ∧ x.2 ≠ some s}] ≤
      65 * ((4 * n + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 2 +
        2 * ((4 * n + 1 : ℕ) : ℝ) * Real.exp (-((κ : ℝ) * γ ^ 2) / 128) := by
  classical
  let μ := PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod r))
  let draw := trialDraw r (4 * n + 1) m h
  let Choice := (Fin (4 * n + 1) ↪ Fin m) × (Fin (4 * n + 1) → ZMod r)
  let kernel := fun (A : Matrix (Fin m) (Fin n) (ZMod r)) (p : Choice) =>
    plantedTrial r n γ T κ aStar (trialMatrix A p.1 p.2) s (trialLabels e p.1 p.2)
  let reveals := fun p : Choice => IsRevealing T γ (trialLabels e p.1 p.2) ∧
    IsLight (trialLabels e p.1 p.2)
  let E : Set (Choice × Option (Fin n → ZMod r)) := {x | reveals x.1 ∧ x.2 ≠ some s}
  let err := 65 * ((4 * n + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 2 +
    2 * ((4 * n + 1 : ℕ) : ℝ) * Real.exp (-((κ : ℝ) * γ ^ 2) / 128)
  have herr : 0 ≤ err := by positivity
  simp only [trialWithDraw]
  change Pr[μ.bind (fun A => draw.bind fun p => (kernel A p).map (p, ·)), E] ≤ err
  rw [PMF.bind_comm μ draw, toOuterMeasure_bind_toReal_eq_sum]
  calc
    _ ≤ ∑ p, (draw p).toReal * err := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p ∈ draw.support
      · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        by_cases hrev : reveals p
        · have hpre : (fun c => (p, c)) ⁻¹' E = {c | c ≠ some s} := by
            ext c
            change reveals p ∧ c ≠ some s ↔ c ≠ some s
            simp only [hrev, true_and]
          have hscaled : μ.bind (fun A => kernel A p) =
              (PMF.uniformOfFintype (Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r))).bind
                fun A => plantedTrial r n γ T κ aStar A s (trialLabels e p.1 p.2) := by
            rw [← uniform_map_trialMatrix p.1 p.2 (trialDraw_ne_zero (Fact.out : Nat.Prime r).two_le h hp)]
            simp only [PMF.bind_map, Function.comp_def, kernel, μ]
          rw [← PMF.map_bind, PMF.toOuterMeasure_map_apply, hpre, hscaled]
          refine (plantedTrial_failure_le hsyndrome hsupport hr2 hn hτ0 hτ1 hγ0 hγ1 T hgap
            s (trialLabels e p.1 p.2) hrev.1 hrev.2 hκ href).trans ?_
          have hr : (1 : ℝ) ≤ r := by exact_mod_cast (Fact.out : Nat.Prime r).one_lt.le
          have hrank : (r : ℝ) ^ (-(3 * (n : ℤ))) ≤ (r : ℝ) ^ (-(n : ℤ)) :=
            zpow_le_zpow_right₀ hr (by omega)
          have hcoef : (2 : ℝ) ≤ ((4 * n + 1 : ℕ) : ℝ) * γ⁻¹ ^ 2 := by
            have hγ : (1 : ℝ) ≤ γ⁻¹ := (one_le_inv₀ hγ0).mpr hγ1
            have hd : (2 : ℝ) ≤ ((4 * n + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show 2 ≤ 4 * n + 1 by omega)
            calc
              (2 : ℝ) ≤ ((4 * n + 1 : ℕ) : ℝ) * 1 ^ 2 := by simpa using hd
              _ ≤ _ := by gcongr
          have hmul := mul_le_mul_of_nonneg_right hcoef
            (show 0 ≤ (r : ℝ) ^ (-(n : ℤ)) by positivity)
          unfold err
          linarith only [hrank, hmul]
        · have hpre : (fun c => (p, c)) ⁻¹' E = ∅ := by
            ext c
            change (reveals p ∧ c ≠ some s) ↔ False
            simp only [hrev, false_and]
          rw [← PMF.map_bind, PMF.toOuterMeasure_map_apply, hpre, MeasureTheory.measure_empty,
            ENNReal.toReal_zero]
          exact herr
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hp, ENNReal.toReal_zero, zero_mul, zero_mul]
    _ = err := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

end LevelledHE.Lib.Amplification

end
