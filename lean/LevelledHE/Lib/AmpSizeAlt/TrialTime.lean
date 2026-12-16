module

public import LevelledHE.Lib.AmpSizeAlt.TrialResumeTime
import LevelledHE.Lib.AmpSizeAlt.SupportCollectTime
import LevelledHE.Lib.AmpSizeAlt.AmplifierPrepareTimeBounds
import LevelledHE.Lib.AmpSizeAlt.WordLengths

/-! Tidy execution and a typed clock for a complete streaming trial. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open LevelledHE.Lib.AmpSize
open Cslib.Encoding (length_encProd)

/-- The pre-trial state contains a reference count of at most the prescribed number of trials. -/
theorem length_encTrialSmall_words_le {r n reps trials threshold cutoff ref : ℕ} [NeZero r]
    (hr : r ≤ n) (hreps : reps.size ≤ 4 * n + 20) (htrials : trials.size ≤ n + 5)
    (hthreshold : threshold.size ≤ 4 * n + 20) (hcutoff : cutoff < 2 ^ n) (href : ref ≤ reps)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (oTop : Fin (ampSamples n) → ZMod r) :
    (encTrialSmall (ref, amplifierDataWords r n reps trials threshold cutoff A oTop)).length ≤
      10100 * (n + 1) ^ 10 := by
  have hdata := length_encAmplifierPreparationData_words_le hr hreps htrials hthreshold hcutoff A oTop
  have hcount : (encNat ref).length ≤ 20 * (n + 1) := by
    rw [length_encNat_eq_size]
    have hr := (Nat.size_le_size href).trans hreps
    omega
  have hn : n + 1 ≤ (n + 1) ^ 10 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ 10 by decide)
  change (encProd encNat encAmplifierPreparationData
    (ref, amplifierDataWords r n reps trials threshold cutoff A oTop)).length ≤ _
  rw [length_encProd]
  change 2 * (encNat ref).length + 1 +
    (encAmplifierPreparationData (amplifierDataWords r n reps trials threshold cutoff A oTop)).length ≤ _
  have hcount' := hcount.trans (Nat.mul_le_mul_left 20 hn)
  omega

private theorem length_encPrefixWords_of_small_dims {r n rows cols : ℕ} [NeZero r]
    (hr : r ≤ n) (hrows : rows ≤ 4 * (n + 1)) (hcols : cols ≤ 4 * (n + 1))
    (M : Matrix (Fin rows) (Fin cols) (ZMod r)) (v : Fin rows → ZMod r) :
    (encPrefixWords (kernelMatrixWords M, kernelRowWord v)).length ≤ 213 * (n + 1) ^ 3 := by
  let s := n + 1
  have hb : 2 * r.size + 1 ≤ 3 * s := by dsimp only [s]; have := (Nat.size_le_self r).trans hr; omega
  have hb₂ : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hb₃ : 1 ≤ s ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hrow : cols * (2 * r.size + 1) ≤ 12 * s ^ 2 := calc
    _ ≤ (4 * s) * (3 * s) := Nat.mul_le_mul hcols hb
    _ = _ := by ring
  have hMatrix : (encKernelRows (kernelMatrixWords M)).length ≤ 100 * s ^ 3 := calc
    _ ≤ rows * (2 * (cols * (2 * r.size + 1)) + 1) := length_encKernelRows_words_le M
    _ ≤ (4 * s) * (25 * s ^ 2) := Nat.mul_le_mul hrows (by omega)
    _ = _ := by ring
  have hvec : (encKernelRow (kernelRowWord v)).length ≤ 12 * s ^ 3 := calc
    _ ≤ rows * (2 * r.size + 1) := length_encKernelRow_word_le v
    _ ≤ (4 * s) * (3 * s) := Nat.mul_le_mul hrows hb
    _ = 12 * s ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide))
  change (encProd encKernelRows encKernelRow (kernelMatrixWords M, kernelRowWord v)).length ≤ _
  rw [length_encProd]
  change 2 * (encKernelRows (kernelMatrixWords M)).length + 1 +
    (encKernelRow (kernelRowWord v)).length ≤ 213 * s ^ 3
  omega

private theorem length_trialPrepOutputWords_le {r n : ℕ} [NeZero r] (hr : r ≤ n)
    (p : TrialPrepResult r n) :
    (encTrialPrepOutput (trialPrepOutputWords p)).length ≤ 640 * (n + 1) ^ 3 := by
  have hAt := length_encPrefixWords_of_small_dims hr (by omega) (by omega) p.1.1 p.1.2
  have hG := length_encPrefixWords_of_small_dims hr (by omega) (by omega) p.2.1 p.2.2
  have hpow : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  change (encProd encPrefixWords encPrefixWords
    ((kernelMatrixWords p.1.1, kernelRowWord p.1.2),
      (kernelMatrixWords p.2.1, kernelRowWord p.2.2))).length ≤ _
  rw [length_encProd]
  change 2 * (encPrefixWords (kernelMatrixWords p.1.1, kernelRowWord p.1.2)).length + 1 +
    (encPrefixWords (kernelMatrixWords p.2.1, kernelRowWord p.2.2)).length ≤ _
  omega

/-- A prepared trial has polynomial length. Both the raw trial and the kernel/syndrome words
are sized by the unary dimension. -/
theorem length_encTrialResumeSmall_words_le {r n reps trials threshold cutoff ref : ℕ} [NeZero r]
    (hr : r ≤ n) (hreps : reps.size ≤ 4 * n + 20) (htrials : trials.size ≤ n + 5)
    (hthreshold : threshold.size ≤ 4 * n + 20) (hcutoff : cutoff < 2 ^ n) (href : ref ≤ reps)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (oTop : Fin (ampSamples n) → ZMod r)
    (p : Option (TrialPrepResult r n)) :
    (encTrialResumeSmall
      ((ref, amplifierDataWords r n reps trials threshold cutoff A oTop), p.map trialPrepOutputWords)).length ≤
      22000 * (n + 1) ^ 10 := by
  have hsmall := length_encTrialSmall_words_le hr hreps htrials hthreshold hcutoff href A oTop
  have hpow : 1 ≤ (n + 1) ^ 10 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hcube : (n + 1) ^ 3 ≤ (n + 1) ^ 10 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  change (encProd encTrialSmall (encSilentOption encTrialPrepOutput)
    ((ref, amplifierDataWords r n reps trials threshold cutoff A oTop), p.map trialPrepOutputWords)).length ≤ _
  rw [length_encProd]
  have hprep : (encSilentOption encTrialPrepOutput (p.map trialPrepOutputWords)).length ≤
      641 * (n + 1) ^ 10 := by
    cases p with
    | none => simp
    | some p =>
      simp only [Option.map_some, encSilentOption_some, List.length_cons]
      have h := length_trialPrepOutputWords_le hr p
      omega
  change 2 * (encTrialSmall (ref, amplifierDataWords r n reps trials threshold cutoff A oTop)).length +
    1 + (encSilentOption encTrialPrepOutput (p.map trialPrepOutputWords)).length ≤ _
  omega

/-- Every supported numeric preparation on typed input consists of the retained state and
the encoding of a supported typed preparation. -/
theorem mem_trialPrepareWords_typed {r n reps trials threshold cutoff ref : ℕ} [Fact r.Prime]
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (oTop : Fin (ampSamples n) → ZMod r)
    {q : TrialResumeSmall}
    (hq : q ∈ (trialPrepareWords (ref, amplifierDataWords r n reps trials threshold cutoff A oTop)).eval.support) :
    ∃ p ∈ (cappedTrialPrepared r n (ampSamples n) (Fact.out : r.Prime).two_le
        trialLeftKernelBasis A oTop).eval.support,
      q = ((ref, amplifierDataWords r n reps trials threshold cutoff A oTop), p.map trialPrepOutputWords) := by
  let s : TrialSmall := (ref, amplifierDataWords r n reps trials threshold cutoff A oTop)
  change q ∈ ((fun prep => (s, prep)) <$>
    cappedTrialPreparedWords r n (kernelMatrixWords A) (kernelRowWord oTop)).eval.support at hq
  rw [ProbComp.eval_map, eval_cappedTrialPreparedWords r n _ (Fact.out : r.Prime).two_le,
    PMF.map_comp, PMF.mem_support_map_iff] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact ⟨p, hp, rfl⟩

private noncomputable def prepareTrialWithContext (p : PreparedAmplifierInput) :
    ProbComp TrialResumeInput :=
  (fun q => (q, p.2)) <$> trialPrepareWords p.1

private theorem exists_tidy_prepareTrialWithContext :
    ∃ (q : TrialSmall → ℕ) (C : ℕ),
      PolyBounded (fun a => (encTrialSmall a).length) q ∧
      ComputesTidilyInTimeOn (Operation := Empty) encPreparedAmplifierInput encTrialResumeInput
        (fun a => C * (q a.1 + (encAdvContext a.2).length + 1))
        (fun a => ProbOracleComp.sample (prepareTrialWithContext a)) := by
  obtain ⟨c, d, hPrep⟩ := exists_tidy_sample_of_ppt (Op := Empty) isPPTOn_trialPrepareWords
  obtain ⟨cw, dw, hW⟩ := (isPPTOn_trialPrepareWords.isOraclePPTOn (Operation := Empty)).length_le
  let width (a : TrialSmall) := cw * ((encTrialSmall a).length + 1) ^ dw
  obtain ⟨C, hCopy⟩ := exists_tidy_with_context (ec := encAdvContext) (width := width) hPrep
    (fun a State oracle s z hz => hW a State oracle s z.2 z.1 hz)
  let q (a : TrialSmall) := c * ((encTrialSmall a).length + 1) ^ d +
    width a + 2 * (encTrialSmall a).length + 1
  refine ⟨q, C, ?_, ?_⟩
  · dsimp only [q, width]
    exact (((PolyBounded.const c).mul ((PolyBounded.self.add (.const 1)).pow d)).add
      ((PolyBounded.const cw).mul ((PolyBounded.self.add (.const 1)).pow dw))).add
        ((PolyBounded.const 2).mul .self) |>.add (.const 1)
  simp only [← ProbOracleComp.sample_map] at hCopy
  refine hCopy.mono (fun a => ?_)
  apply Nat.mul_le_mul_left
  dsimp only [q]
  rw [length_encProd encTrialSmall encAdvContext a]
  omega

private theorem polyBounded_of_length_bound {α : Type} {len p : α → ℕ} {B e : ℕ}
    (hp : PolyBounded len p) : ∃ C d : ℕ, ∀ n a, len a ≤ B * (n + 1) ^ e →
      p a ≤ C * (n + 1) ^ d := by
  obtain ⟨c, d, h⟩ := hp.exists_le
  refine ⟨c * (B + 1) ^ d, e * d, fun n a hlen => ?_⟩
  have hpos : 1 ≤ (n + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hbase : len a + 1 ≤ (B + 1) * (n + 1) ^ e := by
    rw [Nat.add_mul, one_mul]
    omega
  calc
    _ ≤ c * (len a + 1) ^ d := h a
    _ ≤ c * ((B + 1) * (n + 1) ^ e) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase d)
    _ = _ := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]

/-- A complete trial has a tidy machine. Its typed clock is polynomial in the dimension and
linear in both the repetition count and the bound on advice and adversary time. -/
theorem exists_tidy_trialWords (D : AdvisedTest) :
    ∃ (t : PreparedAmplifierInput → ℕ) (C d : ℕ),
      ComputesTidilyInTimeOn (Operation := Empty) encPreparedAmplifierInput encBool t
        (fun p => ProbOracleComp.sample (trialWords D p)) ∧
      ∀ (r n : ℕ) [Fact r.Prime] (reps trials threshold cutoff ref k : ℕ) (a : List Bool) (s : ℕ)
        (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (oTop : Fin (ampSamples n) → ZMod r),
        r ≤ n → reps.size ≤ 4 * n + 20 → trials.size ≤ n + 5 → threshold.size ≤ 4 * n + 20 →
        cutoff < 2 ^ n → ref ≤ reps → k ≤ s → a.length ≤ s →
        (∀ x ∈ Set.range (encPrefixInput r (2 * n + 1) (4 * n + 1)), D.time ((k, a), x) ≤ s) →
        t ((ref, amplifierDataWords r n reps trials threshold cutoff A oTop), (k, a)) ≤
          C * (n + 1) ^ d * (reps + 1) * (s + 1) := by
  obtain ⟨tCollect, Ccollect, dCollect, hCollect, hCollectBound⟩ := exists_tidy_supportCollect D
  obtain ⟨tResume, pResume, Cresume, hpResume, hResume, hResumeBound⟩ :=
    exists_tidy_resumeTrialWords D hCollect
  obtain ⟨pPrep, Cprep, hpPrep, hPrep⟩ := exists_tidy_prepareTrialWithContext
  have hMachine := tidy_bind_closed hPrep hResume
  have hLaw (a : PreparedAmplifierInput) :
      prepareTrialWithContext a >>= resumeTrialWords D = trialWords D a := by
    simp only [prepareTrialWithContext, bind_map_left, trialWords]
  simp only [hLaw] at hMachine
  obtain ⟨Bprep, dPrep, hPrepPoly⟩ := polyBounded_of_length_bound (B := 10100) (e := 10) hpPrep
  obtain ⟨Bresume, dResume, hResumePoly⟩ := polyBounded_of_length_bound (B := 22000) (e := 10) hpResume
  let d := max dPrep (max dResume dCollect)
  let C := 5 * Cprep * (Bprep + 4) + Cresume * (Bresume + 4 + Ccollect) + 9
  refine ⟨_, C, d, hMachine, ?_⟩
  intro r n hPrime reps trials threshold cutoff ref k a s A oTop hr hreps htrials hthreshold hcutoff href hk ha htime
  let _ : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  let small : TrialSmall := (ref, amplifierDataWords r n reps trials threshold cutoff A oTop)
  let V := (encAdvContext (k, a)).length
  let budget := (n + 1) ^ d * (reps + 1) * (s + 1)
  have hdim (e : ℕ) (he : e ≤ d) : (n + 1) ^ e ≤ budget := by
    exact (Nat.pow_le_pow_right (Nat.succ_pos n) he).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos reps)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos s)))
  have hs : s + 1 ≤ budget := by
    have hd : 0 < (n + 1) ^ d := Nat.pow_pos (Nat.succ_pos n)
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hd (Nat.succ_pos reps))
  have hV : V + 1 ≤ 4 * budget := by
    have hlen : V ≤ 3 * (s + 1) := by
      dsimp only [V]
      simp only [encAdvContext, length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
      omega
    have := Nat.mul_le_mul_left 3 hs
    omega
  have hprep : pPrep small + V + 1 ≤ (Bprep + 4) * budget := by
    have hp := hPrepPoly n small (length_encTrialSmall_words_le hr hreps htrials hthreshold hcutoff href A oTop)
    rw [Nat.add_mul, Nat.add_assoc]
    exact Nat.add_le_add (hp.trans (Nat.mul_le_mul_left _ (hdim _ (le_max_left _ _)))) hV
  have hresume : supportClock (prepareTrialWithContext (small, (k, a))) tResume ≤
      Cresume * (Bresume + 4 + Ccollect) * budget := by
    apply supportClock_le
    intro b hb
    rw [prepareTrialWithContext, ProbComp.eval_map, PMF.mem_support_map_iff] at hb
    obtain ⟨q, hq, rfl⟩ := hb
    obtain ⟨p, _, rfl⟩ := mem_trialPrepareWords_typed A oTop hq
    have hqLen := length_encTrialResumeSmall_words_le hr hreps htrials hthreshold hcutoff href A oTop p
    have hqPoly := (hResumePoly n _ hqLen).trans
      (Nat.mul_le_mul_left Bresume (hdim _ ((le_max_left _ _).trans (le_max_right _ _))))
    let state : TrialResumeInput := ((small, p.map trialPrepOutputWords), (k, a))
    have hcollect : (if state.1.2.isSome then tCollect (trialCollectInput state) else 0) ≤
        Ccollect * budget := by
      cases p with
      | none => exact Nat.zero_le _
      | some p =>
        change tCollect (4 * n + 1, (((reps, r, n), kernelMatrixWords p.2.1,
          kernelRowWord p.2.2), (k, a))) ≤ _
        have ht := hCollectBound r n reps k a s p.2.1 p.2.2 hr hreps hk ha htime
        apply ht.trans
        dsimp only [budget]
        rw [← Nat.mul_assoc Ccollect, ← Nat.mul_assoc Ccollect]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos n) ((le_max_right _ _).trans (le_max_right _ _)))))
    change tResume state ≤ _
    apply (hResumeBound state).trans
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul, Nat.add_mul]
    change pResume state.1 ≤ Bresume * budget at hqPoly
    have hu := Nat.add_le_add (Nat.add_le_add hqPoly hV) hcollect
    change pResume state.1 + V + (if state.1.2.isSome then tCollect (trialCollectInput state) else 0) + 1 ≤ _
    omega
  have hpositive : 0 < budget := (Nat.zero_lt_succ s).trans_le hs
  change 5 * (Cprep * (pPrep small + V + 1)) +
      supportClock (prepareTrialWithContext (small, (k, a))) tResume + 9 ≤
    C * (n + 1) ^ d * (reps + 1) * (s + 1)
  calc
    _ ≤ 5 * (Cprep * ((Bprep + 4) * budget)) + Cresume * (Bresume + 4 + Ccollect) * budget + 9 * budget :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprep)) hresume)
        (Nat.le_mul_of_pos_right _ hpositive)
    _ = _ := by dsimp only [C, budget]; ring

end LevelledHE.Lib.AmpSizeAlt

end
