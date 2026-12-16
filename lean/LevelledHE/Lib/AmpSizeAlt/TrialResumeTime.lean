module

public import LevelledHE.Lib.AmpSize.TrialWords
public import LevelledHE.Lib.AmpSizeAlt.CoordinateLoop
import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime

/-! A tidy trial continuation with a clock for the selected preparation branch. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability LevelledHE.Lib.AmpSize
open Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open Cslib.Encoding (length_encProd)

private abbrev TrialCollectSmall := ℕ × ((ℕ × (ℕ × ℕ)) × PrefixWords)

private abbrev encTrialCollectSmall : TrialCollectSmall ↪ List Bool :=
  encProd encUnary (encProd (encProd encNat (encProd encNat encUnary)) encPrefixWords)

private def trialCollectSmall (s : TrialResumeSmall) : TrialCollectSmall :=
  let a := trialCollectInput (s, (0, []))
  (a.1, a.2.1)

private theorem computableInPolyTime_trialCollectSmall :
    ComputableInPolyTime trialCollectSmall encTrialResumeSmall encTrialCollectSmall := by
  polytime [trialCollectSmall, trialCollectInput, encTrialResumeSmall, encTrialSmall,
    encAmplifierPreparationData, encTrialPrepOutput, encTrialCollectSmall, encPrefixWords]

private theorem exists_inO_trialCollectInput :
    ∃ p : TrialResumeSmall → ℕ, PolyBounded (fun s => (encTrialResumeSmall s).length) p ∧
      ComputableInO trialCollectInput encTrialResumeInput (encProd encUnary encSupportCountContext)
        (fun q => p q.1 + (encAdvContext q.2).length)
        (fun q => p q.1 + (encAdvContext q.2).length) := by
  obtain ⟨p, hp, hsmall⟩ := exists_inO_map_left (ec := encAdvContext)
    computableInPolyTime_trialCollectSmall
  let encData := encProd (encProd encNat (encProd encNat encUnary)) encPrefixWords
  have hs := ComputableInDegree.fst (encProd encUnary encData) encAdvContext
  have hctx := ComputableInDegree.snd (encProd encUnary encData) encAdvContext
  have hreframe : ComputableInDegree
      (fun x : TrialCollectSmall × AdvContext => (x.1.1, x.1.2, x.2))
      (encProd encTrialCollectSmall encAdvContext) (encProd encUnary encSupportCountContext) 1 1 :=
    hs.fst'.prod (hs.snd'.prod hctx)
  exact ⟨p, hp, (ComputableInO.of_linear hreframe).comp_linear hsmall⟩

private def trialCountWidth (s : TrialResumeSmall) : ℕ :=
  (trialCollectSmall s).1 * (2 * (encNat (trialCollectSmall s).2.1.1).length + 1)

private theorem polyBounded_trialCountWidth :
    PolyBounded (fun s => (encTrialResumeSmall s).length) trialCountWidth := by
  have h := computableInPolyTime_trialCollectSmall
  have hd : PolyBounded (fun s => (encTrialResumeSmall s).length)
      (fun s => (trialCollectSmall s).1) := by
    simpa only [encUnary_apply, List.length_replicate] using h.fst'.polyBounded_length
  exact hd.mul (((PolyBounded.const 2).mul h.snd'.fst'.fst'.polyBounded_length).add (.const 1))

private theorem length_trialCounts_le (D : AdvisedTest) (q : TrialResumeInput) {counts : List ℕ}
    (h : counts ∈ (collectCounts (indexedSupportCount D) (trialCollectInput q)).eval.support) :
    (encKernelRow counts).length ≤ trialCountWidth q.1 := by
  rw [collectCounts, ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨values, hvalues, rfl⟩ := h
  rw [ProbComp.eval_pi_eq_piFin, PMF.mem_support_piFin_iff] at hvalues
  have hlen := length_encList_le encNat (List.ofFn values)
      (b := (encNat (trialCollectSmall q.1).2.1.1).length) (by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact length_encNat_mono (indexedSupportCount_support_le D
      (i.val, (trialCollectInput q).2) (hvalues i)))
  rw [List.length_ofFn] at hlen
  exact hlen

private theorem computableInPolyTime_trialResumePost :
    ComputableInPolyTime (fun p : TrialResumeSmall × List ℕ =>
      finishTrialInput (trialFinishInput p))
      (encProd encTrialResumeSmall encKernelRow) encBool := by
  exact computableInPolyTime_trialFinishWords.comp (by
    polytime [trialFinishInput, encTrialFinishInput, encTrialResumeSmall, encTrialSmall,
      encAmplifierPreparationData, encTrialPrepOutput])

/-- The trial continuation charges the coordinate loop only for a successful preparation.
Its other costs are polynomial in the small trial state and linear in the advised context. -/
theorem exists_tidy_resumeTrialWords (D : AdvisedTest) {tCollect : ℕ × SupportCountContext → ℕ}
    (hCollect : ComputesTidilyInTimeOn (Operation := Empty)
      (encProd encUnary encSupportCountContext) encKernelRow tCollect
      (fun x => ProbOracleComp.sample (collectCounts (indexedSupportCount D) x))) :
    ∃ (t : TrialResumeInput → ℕ) (p : TrialResumeSmall → ℕ) (C : ℕ),
      PolyBounded (fun s => (encTrialResumeSmall s).length) p ∧
      ComputesTidilyInTimeOn (Operation := Empty) encTrialResumeInput encBool t
        (fun q => ProbOracleComp.sample (resumeTrialWords D q)) ∧
      ∀ q, t q ≤ C * (p q.1 + (encAdvContext q.2).length +
        (if q.1.2.isSome then tCollect (trialCollectInput q) else 0) + 1) := by
  let L (s : TrialResumeSmall) := (encTrialResumeSmall s).length
  let V (q : TrialResumeInput) := (encAdvContext q.2).length
  let size (q : TrialResumeInput) := (encTrialResumeInput q).length
  have hsize (q : TrialResumeInput) : size q = 2 * L q.1 + 1 + V q :=
    length_encProd _ _ q
  obtain ⟨prepare, hprepare, harg⟩ := exists_inO_trialCollectInput
  let read (q : TrialResumeInput) := prepare q.1 + size q
  have harg' : ComputableInO trialCollectInput encTrialResumeInput
      (encProd encUnary encSupportCountContext) read read :=
    harg.mono_le (fun q => by dsimp only [read]; rw [hsize]; dsimp only [V]; omega)
      (fun q => by dsimp only [read]; rw [hsize]; dsimp only [V]; omega)
  have hframe : ComputableInDegree (fun q : TrialResumeInput => delimit (encTrialResumeSmall q.1))
      encTrialResumeInput encBits 1 1 :=
    (ComputableInDegree.of_delimit (encIn := encTrialResumeSmall) (encMid := encBits)
      (f := fun s => delimit (encTrialResumeSmall s)) (fun _ => rfl)).comp
      (ComputableInDegree.fst encTrialResumeSmall encAdvContext)
  have hkeep : ComputableInO (fun q : TrialResumeInput => delimit (encTrialResumeSmall q.1))
      encTrialResumeInput encBits read read :=
    (ComputableInO.of_linear hframe).mono_le (fun _ => Nat.le_add_left _ _)
      (fun _ => Nat.le_add_left _ _)
  obtain ⟨T, S, hT, _, hpost⟩ := computableInPolyTime_trialResumePost.exists_computableInO
  obtain ⟨cPost, degree, hTbound⟩ := hT.exists_le
  let finish (s : TrialResumeSmall) := cPost * (2 * L s + 1 + trialCountWidth s + 1) ^ degree
  have hfinish : PolyBounded (fun s => L s) finish := by
    have hb := ((((PolyBounded.const 2).mul .self).add (.const 1)).add
      polyBounded_trialCountWidth).add (.const 1)
    exact (PolyBounded.const cPost).mul (hb.pow degree)
  obtain ⟨cYes, hYes⟩ := exists_computesTidily_map_with_retained (finish := fun q => finish q.1)
    hCollect harg' hkeep hpost (fun q _ oracle s z hz => by
      have hc := mem_eval_support_of_runWith_sample _ oracle s z hz
      refine (hTbound (q.1, z.1)).trans ?_
      rw [length_encProd]
      have hlen := length_trialCounts_le D q hc
      dsimp only [finish, L]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  let flag (s : TrialResumeSmall) : List Bool := if s.2.isSome then [true] else []
  have hflag : ComputableInPolyTime flag encTrialResumeSmall encBits :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
      (fun b : Bool => if b then [true] else [])).comp
      (ComputableInPolyTime.optionIsSome (ComputableInPolyTime.snd encTrialSmall
        (encSilentOption encTrialPrepOutput)))
  obtain ⟨Tflag, Sflag, hTflag, _, hflagInO⟩ := hflag.exists_computableInO
  obtain ⟨cTest, hTest⟩ := exists_tidy_pure_of_inO (Op := Empty)
    (hflagInO.comp (ComputableInO.fstAfterFrame encTrialResumeSmall encAdvContext))
  obtain ⟨cNo, hNo⟩ := exists_tidy_pure_of_inO (Op := Empty)
    (ComputableInO.of_linear (ComputableInDegree.const false :
      ComputableInDegree (fun _ : TrialResumeInput => false) encTrialResumeInput encBool 1 0))
  have hbranch := EfficiencyAlt.tidy_cond_of_test (condition := fun q : TrialResumeInput => q.1.2.isSome)
    hTest hYes hNo
  have hprog : (fun q : TrialResumeInput => if q.1.2.isSome then
      (fun b => finishTrialInput (trialFinishInput (q.1, b))) <$>
        (ProbOracleComp.sample (spec := fun _ : Empty × List Bool => List Bool)
          (collectCounts (indexedSupportCount D) (trialCollectInput q))) else pure false) =
      fun q => ProbOracleComp.sample (spec := fun _ : Empty × List Bool => List Bool)
        (resumeTrialWords D q) := by
    funext q
    cases hc : q.1.2.isSome <;>
      simp [resumeTrialWords, hc, trialCollectCounts, ProbOracleComp.sample_pure,
        ProbOracleComp.sample_map]
  rw [hprog] at hbranch
  let p (s : TrialResumeSmall) := prepare s + finish s + Tflag s + 2 * L s + 1
  let units (q : TrialResumeInput) := p q.1 + V q +
    (if q.1.2.isSome then tCollect (trialCollectInput q) else 0) + 1
  let C := cTest + cYes + cNo + 10
  have hp : PolyBounded (fun s => L s) p :=
    (((hprepare.add hfinish).add hTflag).add ((PolyBounded.const 2).mul .self)).add (.const 1)
  refine ⟨fun q => C * units q, p, C, hp, hbranch.mono ?_, fun _ => le_rfl⟩
  intro q
  have htest : L q.1 + Tflag q.1 + 1 ≤ units q := by
    dsimp only [units, p]
    omega
  have hone : 1 ≤ units q := by dsimp only [units]; omega
  change cTest * (L q.1 + Tflag q.1 + 1) +
    (if q.1.2.isSome then cYes * (read q + tCollect (trialCollectInput q) + finish q.1 + 1)
      else cNo * (size q + 1)) + 10 ≤ C * units q
  have hselected :
      (if q.1.2.isSome then cYes * (read q + tCollect (trialCollectInput q) + finish q.1 + 1)
        else cNo * (size q + 1)) ≤ (cYes + cNo) * units q := by
    cases hc : q.1.2.isSome with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hle : size q + 1 ≤ units q := by
        rw [hsize]
        simp only [units, p, hc, Bool.false_eq_true, ite_false]
        omega
      exact (Nat.mul_le_mul_left _ hle).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    | true =>
      simp only [ite_true]
      have hle : read q + tCollect (trialCollectInput q) + finish q.1 + 1 ≤ units q := by
        dsimp only [read]
        rw [hsize]
        simp only [units, p, hc, ite_true]
        omega
      exact (Nat.mul_le_mul_left _ hle).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  calc
    _ ≤ cTest * units q + (cYes + cNo) * units q + 10 * units q :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ htest) hselected)
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 10 hone)
    _ = _ := by dsimp only [C]; ring

end LevelledHE.Lib.AmpSizeAlt

end
