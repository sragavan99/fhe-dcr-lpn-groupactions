module

public import LevelledHE.Lib.SELevelled.Reachable
public import LevelledHE.Proofs.lem_se_lanes
public import LevelledHE.Proofs.lem_se_samplers
public import LevelledHE.Proofs.lem_se_uniform_sampler
public import CslibFrontier.Probability.PMF.Bind
import LevelledHE.Sanity.Levelled

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability
open LevelledHE.SE
open scoped ENNReal

theorem pass_iff (lam : ℕ) : SE.paramsTestsPass lam = true ↔ SE.SetupTests lam := by
  simp only [SE.paramsTestsPass, decide_eq_true_eq]

/-- A supported encryption batch has one fresh word at each input of the circuit. -/
theorem fresh_batch_support {m : ℕ} (lam : ℕ) (pk : List Bool) (μ : Fin m → Bool)
    {cs : List (List Bool)}
    (hcs : cs ∈ (SE.DrawComp.run ((List.finRange m).mapM fun i => SE.freshEnc lam pk (μ i))).eval.support) :
    cs.length = m ∧
      ∀ i : Fin m, cs.getD i [] ∈ (SE.DrawComp.run (SE.freshEnc lam pk (μ i))).eval.support := by
  refine ⟨(length_of_mem_draw_mapM _ _ hcs).trans List.length_finRange, ?_⟩
  intro i
  let j : Fin (List.finRange m).length := ⟨i, by rw [List.length_finRange]; exact i.isLt⟩
  have hj : (List.finRange m).get j = i := by rw [List.get_eq_getElem, List.getElem_finRange]; rfl
  have h := (PMF.mem_support_map_iff
    (fun (xs : List (List Bool)) => xs.getD j []) _ (cs.getD i [])).mpr ⟨cs, hcs, rfl⟩
  simp only [eval_draw, Lanes.evalWith_mapM_getD, hj] at h
  rwa [← eval_draw] at h

/-- Failed tests make the raw correctness experiment deterministic, following the
clear-branch argument of Part I's `Lib.Correct.correctnessError_zero`. -/
theorem raw_correctness_zero (P : SE.PrimeSampler) (lam L : ℕ) (D : Σ m, SchemeCircuit m)
    (μ : Fin D.1 → Bool) (ht : ¬ SE.SetupTests lam) :
    (SE.levelledCorrectnessError P lam L D μ).succProbability = 0 := by
  have hpass : ¬ SE.paramsTestsPass lam = true := fun h => ht ((pass_iff lam).mp h)
  have hread (i : Fin D.1) :
      (((List.finRange D.1).map (fun j => [μ j])).getD i []).headD false = μ i := by
    have hi : i.val < ((List.finRange D.1).map (fun j => [μ j])).length := by simp
    rw [List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_finRange]
    rfl
  change (ProbComp.eval (SE.levelledCorrectnessError P lam L D μ) true).toNNReal = 0
  simp only [SE.levelledCorrectnessError, SE.keyGen, SE.freshEnc, SE.levelledEval, SE.levelledDec,
    ite_eq_right hpass, List.mapM_pure, pure_bind, eval_draw_pure, hread, List.headD_cons,
    bne_self_eq_false, PMF.pure_apply, Bool.true_eq_false, ite_false, ENNReal.toNNReal_zero]

/-- The dummy event in ordinary KeyGen is exactly prime exhaustion or collision. The unit
draw's failure has a fallback seed. -/
theorem keyGenAt_none (P : SE.PrimeSampler) (p : SE.SchemeParams) (L : ℕ) :
    (SE.keyGenAt P p L).eval none = (SE.drawModulus P p.t).eval none := by
  have hdata : (SE.keyGenAt P p L).eval none = (SE.drawModulusAndBase P p.t).eval none := by
    rw [SE.keyGenAt, ProbComp.eval_bind, PMF.bind_apply, tsum_eq_single none]
    · simp only [ProbComp.eval_pure, PMF.pure_apply_self, mul_one]
    · intro o ho
      cases o with
      | none => exact (ho rfl).elim
      | some Ng =>
        cases Ng
        rw [ProbComp.eval_map, PMF.map_apply_eq_zero_of_forall_ne _ ?_, mul_zero]
        intro _ _ h
        cases h
  rw [hdata]
  simp only [SE.drawModulusAndBase, SE.drawSetup, SE.drawSetupSample, ProbComp.eval_map,
    ProbComp.eval_bind, PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_apply, tsum_eq_single none]
  · simp only [SE.drawSetupSampleAt, eval_draw_pure, PMF.pure_map, Function.comp_apply,
      Option.map_none, PMF.pure_apply_self, mul_one]
  · intro pq h
    cases pq with
    | none => exact (h rfl).elim
    | some pq =>
      obtain ⟨a, b⟩ := pq
      simp only [SE.drawSetupSampleAt, eval_draw_bind, eval_draw_pure, PMF.map_bind, PMF.pure_map]
      simp only [Function.comp_apply, Option.map_some]
      have hzero : ((SE.DrawComp.run (OracleComp.query (SE.SamplerRequest.unit p.t (a * b)))).eval.bind
            (fun seed => PMF.pure (some (a * b, SE.baseFromSeed (a * b) (seed.getD 1))))) none = 0 :=
          PMF.bind_apply_eq_zero_of_forall_eq_zero _ (fun _ _ => PMF.pure_apply_of_ne _ _ (by simp))
      rw [hzero, mul_zero]

private noncomputable def errorTail (lam : ℕ) (keys : SE.LevelledKeys) (D : Σ m, SchemeCircuit m)
    (μ : Fin D.1 → Bool) : SE.DrawComp Bool := do
  let cs ← (List.finRange D.1).mapM fun i => SE.freshEnc lam keys.pk (μ i)
  let c ← SE.levelledEval lam keys.evk D cs
  pure (SE.levelledDec lam keys.sk c != D.2.eval SE.schemeInterpretation μ 0)

/-- The fixed-key error estimate holds after averaging independently encrypted inputs. -/
private theorem ordinary_error_le (P : SE.PrimeSampler) (lam L : ℕ) (data : SE.LevelledKeyData)
    (hd : data.WellFormed P lam L) (D : Σ m, SchemeCircuit m)
    (μ : Fin D.1 → Bool) (hdepth : SE.schemeDepth D.2 ≤ L) :
    Pr[(SE.DrawComp.run (errorTail lam (data.words (SE.params lam)) D μ)).eval,
        {true}] ≤ Real.exp (-81 * ((SE.params lam).v : ℝ) ^ 2) := by
  let p := SE.params lam
  let keys := data.words p
  unfold errorTail
  rw [eval_draw_bind]
  apply Lanes.prob_bind_le _ _ _ (Real.exp_nonneg _)
  intro cs hcs
  obtain ⟨hlen, hfresh⟩ := fresh_batch_support lam keys.pk μ hcs
  have ht := (lem_se_lanes P lam L hd.1 data hd D.1 D.2 hdepth μ cs hlen hfresh).2
  rw [eval_draw_bind]
  change Pr[((SE.DrawComp.run (SE.levelledEval lam keys.evk D cs)).eval).map
    (fun c => SE.levelledDec lam keys.sk c != D.2.eval SE.schemeInterpretation μ 0), {true}] ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  have he : (fun c => SE.levelledDec lam keys.sk c != D.2.eval SE.schemeInterpretation μ 0) ⁻¹' {true} =
      {c | SE.levelledDec lam keys.sk c ≠ D.2.eval SE.schemeInterpretation μ 0} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, bne_iff_ne]
  rw [he]
  cases L with
  | zero =>
    rw [ht.1 rfl]
    exact Real.exp_nonneg _
  | succ L =>
    exact (ht.2 (Nat.succ_pos _)).1.trans (ht.2 (Nat.succ_pos _)).2

/-- Only the dummy outcome and fixed ordinary error remain after averaging KeyGen.
This is the SE adapter to Part I's `Lib.Correct.correctnessError_le`. -/
theorem passing_correctness_le (P : SE.PrimeSampler) (lam L : ℕ) (ht : SE.SetupTests lam)
    (D : Σ m, SchemeCircuit m) (μ : Fin D.1 → Bool) (hd : SE.schemeDepth D.2 ≤ L)
    (htmem : (SE.params lam).t ∈ P.lengths) :
    ((SE.levelledCorrectnessError P lam L D μ).succProbability : ℝ) ≤
      P.dummyBound (SE.params lam).t + Real.exp (-81 * ((SE.params lam).v : ℝ) ^ 2) := by
  let p := SE.params lam
  let laws := (SE.keyGenAt P p L).eval
  let f : Option SE.LevelledKeyData → PMF Bool := fun o =>
    (SE.DrawComp.run (errorTail lam ((o.map (SE.LevelledKeyData.words p)).getD .dummy) D μ)).eval
  have hkeyGen : (SE.levelledCorrectnessError P lam L D μ).eval = laws.bind f := by
    simp only [SE.levelledCorrectnessError, SE.keyGen, (pass_iff lam).mpr ht, ite_true,
      ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def, laws, f, errorTail]
    rfl
  change ((ENNReal.toNNReal ((SE.levelledCorrectnessError P lam L D μ).eval true) : NNReal) : ℝ) ≤ _
  rw [hkeyGen]
  change ((laws.bind f) true).toReal ≤ _
  have h := Lanes.prob_bind_le_add laws f {none} {true} (Real.exp_nonneg _) (fun o ho hn => by
    cases o with
    | none => exact (hn rfl).elim
    | some data => exact ordinary_error_le P lam L data ⟨ht, ho⟩ D μ hd)
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h
  have hm : (laws none).toReal ≤ P.dummyBound p.t := by
    rw [show laws none = (SE.drawModulus P p.t).eval none from keyGenAt_none P p L]
    exact (lem_se_samplers.1 P p.t ht.t_ge htmem).2.1
  exact h.trans (add_le_add_left hm _)

/-- The numerical data of a uniform instance agree with those of the canonical witness. -/
theorem uniform_tail (P : SE.PrimeSampler) (hu : P.IsUniform) (lam : ℕ) (ht : SE.SetupTests lam) :
    (SE.params lam).t ∈ P.lengths ∧
      P.dummyBound (SE.params lam).t + Real.exp (-81 * ((SE.params lam).v : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (-10 * ((SE.params lam).v : ℝ) ^ 2) := by
  obtain ⟨Q, hQ, _, _, _, hsharp, htests⟩ := lem_se_uniform_sampler.2
  obtain ⟨hm, hv, _⟩ := htests lam ht
  refine ⟨hu.2.1.symm ▸ hQ.2.1 ▸ hm, ?_⟩
  have he (t : ℕ) : P.dummyBound t = Q.dummyBound t := by
    unfold SE.PrimeSampler.dummyBound
    rw [hu.2.2.1, hu.2.2.2, hQ.2.2.1, hQ.2.2.2]
  rw [he]
  exact (hsharp (SE.params lam).v hv).2.2.2.1

theorem raw_correctness_bounds (P : SE.PrimeSampler) : SE.LevelledCorrectnessBounds P := by
  intro lam L D μ hd
  dsimp only
  by_cases ht : SE.SetupTests lam
  · refine ⟨passing_correctness_le P lam L ht D μ hd, (fun h => (h ht).elim), ?_⟩
    intro hu
    obtain ⟨hm, hb⟩ := uniform_tail P hu lam ht
    exact (passing_correctness_le P lam L ht D μ hd hm).trans hb
  · rw [raw_correctness_zero P lam L D μ ht]
    refine ⟨?_, fun _ => rfl, fun _ => by positivity⟩
    intro hm
    have hδ : 0 ≤ P.delta (SE.params lam).t := ENNReal.toReal_nonneg.trans (P.failure_le _ hm)
    have hε : 0 ≤ P.epsilon (SE.params lam).t :=
      ENNReal.toReal_nonneg.trans (P.atom_le _ hm 2 Nat.prime_two)
    simp only [NNReal.coe_zero, SE.PrimeSampler.dummyBound]
    positivity

/-- Both secret formats follow directly from the key generator's branch and field layout. -/
theorem raw_secret_shape (P : SE.PrimeSampler) (lam L : ℕ)
    (keys : SE.LevelledKeys) (hk : keys ∈ (SE.keyGen P lam L).eval.support) :
    (¬ SE.SetupTests lam → keys.sk.length = 0) ∧
    (SE.SetupTests lam →
      (keys = SE.LevelledKeys.dummy ∧ keys.sk.length = 1) ∨
      (keys.sk.headD false = true ∧ keys.sk.length = 1 + 4 * (SE.params lam).t + (SE.params lam).ell)) := by
  constructor
  · intro ht
    rw [SE.keyGen, ite_eq_right (fun h => ht ((pass_iff lam).mp h)),
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
    subst keys
    rfl
  · intro ht
    rw [SE.keyGen, ite_eq_left ((pass_iff lam).mpr ht), ProbComp.eval_map, PMF.mem_support_map_iff] at hk
    obtain ⟨d, _, rfl⟩ := hk
    cases d with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some data =>
      right
      refine ⟨rfl, ?_⟩
      simp only [SE.LevelledKeyData.words, Option.map_some, Option.getD_some, SE.secretKeyWord,
        List.length_cons, List.length_append, Sanity.Levelled.length_writeBits]
      omega

end LevelledHE.Lib.SELevelled

end
