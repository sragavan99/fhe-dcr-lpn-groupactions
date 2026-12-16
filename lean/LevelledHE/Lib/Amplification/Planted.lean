module

public import LevelledHE.Lib.Amplification.Games
public import LevelledHE.Lib.Amplification.Trial
public import LevelledHE.Lib.Amplification.Estimates
public import CslibFrontier.Probability.IID.Event
public import CslibFrontier.Probability.PMF.BindFailure
public import CslibFrontier.Probability.PMF.Bool
public import CslibFrontier.Probability.PMF.Expect

@[expose] public section

namespace LevelledHE.Lib.Amplification

open Cslib Cslib.Crypto Cslib.Probability LevelledHE.Sanity.Amplifier
open scoped Matrix

variable {r n : ℕ} [Fact r.Prime]

private theorem bind_event_le_add_bad {α β : Type} (p : PMF α) (k : α → PMF β)
    (E : Set β) (bad : Set α) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∉ bad, Pr[k a, E] ≤ C) :
    Pr[p.bind k, E] ≤ Pr[p, bad] + C := by
  have hbind := PMF.toOuterMeasure_bind_le_add p k bad E (ENNReal.ofReal C) fun a _ ha =>
    (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hC).mpr (h a ha)
  have hfinite : p.toOuterMeasure bad + ENNReal.ofReal C ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, ENNReal.ofReal_ne_top⟩
  simpa only [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono hfinite hbind

private theorem no_revealing_word_le {α : Type} [Finite α] (q : PMF α) (good : Set α)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hq : γ / 4 ≤ Pr[q, good]) :
    Pr[PMF.pi (fun _ : Fin (ampTrials γ) => q), {xs | ∀ j, xs j ∉ good}] ≤ Real.exp (-4) := by
  change Pr[PMF.pi (fun _ : Fin (ampTrials γ) => q), {xs | ∀ j, xs j ∈ goodᶜ}] ≤ _
  rw [← PMF.piFin_eq_pi, PMF.piFin_const, PMF.toOuterMeasure_iid_forall, ENNReal.toReal_pow]
  have hfail : Pr[q, goodᶜ] ≤ 1 - γ / 4 := by
    rw [PMF.toOuterMeasure_toReal_compl]
    linarith only [hq]
  have hT : 4 ≤ (ampTrials γ : ℝ) * (γ / 4) := by
    have h := (div_le_iff₀ hγ0).mp (ampTrials_lower (γ := γ))
    linarith only [h]
  calc
    _ ≤ (1 - γ / 4) ^ ampTrials γ := pow_le_pow_left₀ ENNReal.toReal_nonneg hfail _
    _ ≤ (Real.exp (-(γ / 4))) ^ ampTrials γ :=
      pow_le_pow_left₀ (by linarith only [hγ1]) (Real.one_sub_le_exp_neg _) _
    _ = Real.exp ((ampTrials γ : ℝ) * (-(γ / 4))) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith only [hT])

open Classical in
/-- Run the trials and validate their candidates at a fixed reference estimate. -/
noncomputable def trialsAndValidation (r n : ℕ) [Fact r.Prime] (γ : ℝ)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) (aStar : ℝ)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) : PMF Bool :=
  (PMF.pi fun _ : Fin (ampTrials γ) =>
    amplifierTrial r n (ampSamples n) γ T (ampReps n γ) A o aStar).map fun cands =>
      decide (∃ (j : Fin (ampTrials γ)) (s' : Fin n → ZMod r),
        cands j = some s' ∧ IsValidCandidate A o s')

private theorem reject_le_no_word_add_trials
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) (aStar : ℝ)
    (s : Fin n → ZMod r) (e : Fin (ampSamples n) → ZMod r) (h : 4 * n + 1 ≤ ampSamples n)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r))
    (hvalid : IsValidCandidate A (A *ᵥ s + e) s)
    (hreveal : γ / 4 ≤ Pr[reusedWord r (4 * n + 1) (ampSamples n) e,
      {f | IsRevealing T γ f ∧ IsLight f}]) :
    Pr[trialsAndValidation r n γ T aStar A (A *ᵥ s + e), {false}] ≤
      Real.exp (-4) + (ampTrials γ : ℝ) *
        Pr[trialWithDraw h γ T (ampReps n γ) aStar A s e,
          {x | (IsRevealing T γ (trialLabels e x.1.1 x.1.2) ∧
            IsLight (trialLabels e x.1.1 x.1.2)) ∧ x.2 ≠ some s}] := by
  classical
  let q := trialWithDraw h γ T (ampReps n γ) aStar A s e
  let law := PMF.pi fun _ : Fin (ampTrials γ) => q
  let Outcome := (((Fin (4 * n + 1) ↪ Fin (ampSamples n)) × (Fin (4 * n + 1) → ZMod r)) ×
    Option (Fin n → ZMod r))
  let GoodWord : Set (Fin (4 * n + 1) → ZMod r) := {f | IsRevealing T γ f ∧ IsLight f}
  let Good : Set Outcome := (fun x => trialLabels e x.1.1 x.1.2) ⁻¹' GoodWord
  let Bad : Set Outcome := {x | x ∈ Good ∧ x.2 ≠ some s}
  let Reject : Set (Fin (ampTrials γ) → Outcome) := {xs |
    ¬ ∃ (j : Fin (ampTrials γ)) (s' : Fin n → ZMod r),
      (xs j).2 = some s' ∧ IsValidCandidate A (A *ᵥ s + e) s'}
  have hGood : γ / 4 ≤ Pr[q, Good] := by
    dsimp only [Good]
    rw [← PMF.toOuterMeasure_map_apply]
    change γ / 4 ≤ Pr[q.map ((fun p => trialLabels e p.1 p.2) ∘ Prod.fst), GoodWord]
    rw [← PMF.map_comp]
    dsimp only [q]
    rw [trialWithDraw_map_fst]
    exact (congrArg (fun p : PMF (Fin (4 * n + 1) → ZMod r) => γ / 4 ≤ Pr[p, GoodWord])
      (trialDraw_map_word h e)).mpr hreveal
  have hreject : Pr[trialsAndValidation r n γ T aStar A (A *ᵥ s + e), {false}] =
      Pr[law, Reject] := by
    have hmarginal :
        (PMF.pi fun _ : Fin (ampTrials γ) => amplifierTrial r n _ γ T (ampReps n γ) A
          (A *ᵥ s + e) aStar) = law.map (fun xs j => (xs j).2) := by
      dsimp only [law]
      rw [← PMF.pi_map]
      exact congrArg PMF.pi (funext fun _ => (trialWithDraw_map_snd h γ T (ampReps n γ) aStar A s e).symm)
    rw [PMF.toOuterMeasure_apply_singleton, trialsAndValidation, hmarginal, PMF.map_comp,
      PMF.map_apply_eq_toOuterMeasure]
    congr 2
    ext xs
    change decide (∃ (j : Fin (ampTrials γ)) (s' : Fin n → ZMod r),
      (xs j).2 = some s' ∧ IsValidCandidate A (A *ᵥ s + e) s') = false ↔ _
    exact decide_eq_false_iff_not
  let U : Set (Fin (ampTrials γ) → Outcome) := {xs | ∀ j, xs j ∉ Good}
  let V : Set (Fin (ampTrials γ) → Outcome) := {xs | ∃ j, xs j ∈ Bad}
  have hcover : Reject ⊆ U ∪ V := by
    intro xs hxs
    by_cases hu : xs ∈ U
    · exact Or.inl hu
    · change ¬ ∀ j, xs j ∉ Good at hu
      obtain ⟨j, hj⟩ := not_forall.mp hu
      exact Or.inr ⟨j, not_not.mp hj, fun hc => hxs ⟨j, s, hc, hvalid⟩⟩
  have hu : Pr[law, U] ≤ Real.exp (-4) := no_revealing_word_le q Good hγ0 hγ1 hGood
  have hv : Pr[law, V] ≤ (ampTrials γ : ℝ) * Pr[q, Bad] := by
    have hsum := PMF.toOuterMeasure_toReal_piFin_exists_le (fun _ : Fin (ampTrials γ) => q)
      (fun _ => Bad)
    simpa only [PMF.piFin_eq_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using hsum
  rw [hreject]
  change _ ≤ Real.exp (-4) + (ampTrials γ : ℝ) * Pr[q, Bad]
  refine (PMF.toOuterMeasure_toReal_mono_on_support law (fun x _ hx => hcover hx)).trans ?_
  refine (le_trans ?_ (add_le_add hu hv))
  simpa only [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)]
    using ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top law U, PMF.toOuterMeasure_ne_top law V⟩)
      (MeasureTheory.measure_union_le U V)

private theorem reject_given_typical_le (hsyndrome : Statements.lem_syndrome)
    (hsupport : Statements.lem_support_test) (hr2 : r ≠ 2) (hn : 1 ≤ n)
    {τ γ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 8) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) (hgap : γ ≤ gap T τ)
    (s : Fin n → ZMod r) (e : Fin (ampSamples n) → ZMod r) (he : IsTypicalBatch τ n e)
    (hreveal : γ / 4 ≤ Pr[reusedWord r (4 * n + 1) (ampSamples n) e,
      {f | IsRevealing T γ f ∧ IsLight f}])
    {aStar : ℝ} (href : |aStar - accStar T| ≤ γ / 16) :
    Pr[(PMF.uniformOfFintype (Matrix (Fin (ampSamples n)) (Fin n) (ZMod r))).bind
      (fun A => trialsAndValidation r n γ T aStar A (A *ᵥ s + e)), {false}] ≤
      Real.exp (-4) + (ampTrials γ : ℝ) *
        (65 * ((4 * n + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 2 +
          2 * ((4 * n + 1 : ℕ) : ℝ) * Real.exp (-((ampReps n γ : ℝ) * γ ^ 2) / 128)) := by
  let matrix := PMF.uniformOfFintype (Matrix (Fin (ampSamples n)) (Fin n) (ZMod r))
  have hd := dim_le_ampSamples hn
  have hκ := (ampReps_pos_and_tail (n := n) hγ0).1
  have hfail := revealing_trial_failure_le hsyndrome hsupport hr2 hn hτ0 (by linarith only [hτ])
    hγ0 hγ1 T hgap s e hd hκ href
  rw [toOuterMeasure_bind_toReal_eq_sum] at hfail ⊢
  refine (PMF.sum_le_affine matrix (fun A => reject_le_no_word_add_trials hγ0 hγ1 T aStar s e hd A
    (isValidCandidate_of_typicalBatch hτ0 hτ A s he) hreveal)).trans ?_
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hfail (Nat.cast_nonneg (ampTrials γ)))

/-- In the real game after top-up, typical batches give independent revealing-word draws. For any
fixed trial, averaging over the shared matrix bounds failures of support recovery. A union bound on
these per-trial events, the empirical weight, and the reference estimate gives acceptance. -/
theorem planted_noTopUp_acceptance
    (hbatch : Statements.lem_batch_reuse) (hcolumn : Statements.lem_column_test)
    (hhoeffding : Statements.lem_hoeffding) (hsupport : Statements.lem_support_test)
    (hsyndrome : Statements.lem_syndrome)
    (hr2 : r ≠ 2) (hn : 16 ≤ n)
    {τ γ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 8)
    (ht : 1 / (n : ℝ) ≤ tauBar r τ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hexp : Real.exp (-((4 * n + 1 : ℕ) : ℝ) / 32) ≤ γ / 8)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) (hgap : γ ≤ gap T τ) :
    (95 / 100 : ℝ) -
      (2 * Real.exp (-((n : ℝ) ^ 5 / 75)) +
        1105 * ((4 * n + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 3) ≤
      ((Game.succProbability
        ((realInputLaw r (ampSamples n) n (replacementNoiseVec r τ (ampSamples n))).bind
          fun p => ampNoTopUp r n γ T p.1 p.2)) : ℝ) := by
  let secret := PMF.uniformOfFintype (Fin n → ZMod r)
  let batch := replacementNoiseVec r τ (ampSamples n)
  let matrix := PMF.uniformOfFintype (Matrix (Fin (ampSamples n)) (Fin n) (ZMod r))
  let reference := referenceEstimate T (ampReps n γ)
  let test := fun (s : Fin n → ZMod r) (e : Fin (ampSamples n) → ZMod r) (aStar : ℝ) =>
    matrix.bind fun A => trialsAndValidation r n γ T aStar A (A *ᵥ s + e)
  let run (s : Fin n → ZMod r) := batch.bind fun e => reference.bind (test s e)
  have hlaw :
      ((realInputLaw r (ampSamples n) n batch).bind fun p => ampNoTopUp r n γ T p.1 p.2) =
        secret.bind run := by
    have hrun (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) :
        ampNoTopUp r n γ T A o =
          reference.bind (fun aStar => trialsAndValidation r n γ T aStar A o) := rfl
    simp only [realInputLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def, hrun, run, secret]
    apply congrArg (PMF.bind secret)
    funext s
    apply congrArg (PMF.bind batch)
    funext e
    exact PMF.bind_comm matrix reference _
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have htpos : 0 < tauBar r τ := (by positivity : 0 < 1 / (n : ℝ)).trans_le ht
  have hτpos : 0 < τ := by
    refine htpos.trans_le (mul_le_of_le_one_left hτ0 ?_)
    exact sub_le_self _ (by positivity)
  let D : ℝ := ((4 * n + 1 : ℕ) : ℝ)
  let K : ℝ := ampReps n γ
  let N : ℝ := ampTrials γ
  let expReps := Real.exp (-(K * γ ^ 2) / 128)
  let expBatch := Real.exp (-((n : ℝ) ^ 5 / 75))
  let trialError := 65 * D * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 2 + 2 * D * expReps
  let goodBatchError := Real.exp (-4) + N * trialError
  have hgood_nonneg : 0 ≤ goodBatchError := by positivity
  have hκ := (ampReps_pos_and_tail (n := n) hγ0).1
  have hreference := referenceEstimate_tail_le hhoeffding T hκ hγ0
  have hbatchBad := atypicalBatch_probability_le hbatch hr2 hn2 hτpos hτ ht
  have hrun (s : Fin n → ZMod r) :
      Pr[run s, {false}] ≤ 2 * expBatch + (2 * expReps + goodBatchError) := by
    change Pr[batch.bind (fun e => reference.bind (test s e)), {false}] ≤ _
    refine (bind_event_le_add_bad batch _ {false} {e | ¬ IsTypicalBatch τ n e}
      (show 0 ≤ 2 * expReps + goodBatchError by positivity) ?_).trans
        (add_le_add hbatchBad (le_refl _))
    intro e he
    have he' : IsTypicalBatch τ n e := not_not.mp he
    have hword := reveals_word_probability_ge hbatch hcolumn hr2 hn2 hτpos hτ ht hγ0 hγ1 hexp T hgap he'
    refine (bind_event_le_add_bad reference _ {false} {aStar | ¬ |aStar - accStar T| ≤ γ / 16}
      hgood_nonneg ?_).trans (add_le_add hreference (le_refl _))
    intro aStar href
    exact reject_given_typical_le hsyndrome hsupport hr2 hn1 hτ0 hτ hγ0 hγ1 T hgap s e he'
      hword (not_not.mp href)
  have htotal : Pr[secret.bind run, {false}] ≤ 2 * expBatch + (2 * expReps + goodBatchError) := by
    rw [toOuterMeasure_bind_toReal_eq_sum]
    exact PMF.sum_mul_le secret _ _ hrun
  rw [PMF.toOuterMeasure_apply_singleton] at htotal
  rw [hlaw, Game.coe_succProbability, PMF.toReal_true_eq_one_sub]
  have hT := ampTrials_upper hγ0 hγ1
  have hcoord : 2 * (1 + D * N) * expReps ≤ 1 / 32 :=
    (ampReps_pos_and_tail (n := n) hγ0).2
  have halgebra : N * (65 * D * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 2) ≤
      1105 * D * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 3 := by
    refine (mul_le_mul_of_nonneg_right hT
      (show 0 ≤ 65 * D * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 2 by positivity)).trans_eq ?_
    ring
  have hsplit : 2 * expReps + goodBatchError =
      Real.exp (-4) + 2 * (1 + D * N) * expReps +
        N * (65 * D * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 2) := by
    unfold goodBatchError trialError
    ring
  rw [hsplit] at htotal
  change (95 / 100 : ℝ) -
      (2 * expBatch + 1105 * D * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 3) ≤ _
  linarith only [htotal, halgebra, hcoord, amp_failure_constants]

end LevelledHE.Lib.Amplification

end
