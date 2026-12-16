module

public import LevelledHE.Lib.Correct.Branches
public import LevelledHE.Statements.lem_lanes
public import LevelledHE.Statements.lem_samplers
import LevelledHE.Sanity.Chain
import LevelledHE.Sanity.Levelled
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Data.List.FinRange

/-! Averaging the fixed-key correctness bound over the fresh inputs and the key-generation coins. -/

@[expose] public section

namespace LevelledHE.Lib.Correct

open Cslib Cslib.Circuits Cslib.Crypto LevelledHE

private theorem eval_run {α : Type} (P : DrawComp α) :
    ProbComp.eval P.run = OracleComp.evalWith
      (fun q => ProbComp.eval (SamplerRequest.sampler q).run) P := by
  rw [DrawComp.run, cappedRun, ProbComp.eval_interpret, OracleComp.evalWith_eq_interpret]

private theorem eval_run_bind {α β : Type} (P : DrawComp α) (f : α → DrawComp β) :
    ProbComp.eval (P >>= f).run = (ProbComp.eval P.run).bind (fun a => ProbComp.eval (f a).run) := by
  simp only [eval_run, OracleComp.evalWith_bind]

private theorem eval_run_pure {α : Type} (a : α) :
    ProbComp.eval (pure a : DrawComp α).run = PMF.pure a := by
  rw [eval_run, OracleComp.evalWith_pure]

private theorem clear_inputs (ℓ : ℕ) (μ : Fin ℓ → Bool) (i : Fin ℓ) :
    ((List.ofFn (fun j => [μ j])).getD i []).headD false = μ i := by
  have hi : i.val < (List.ofFn fun j => [μ j]).length := by simpa only [List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  rfl

/-- If setup fails, all four algorithms follow their deterministic clear branches. -/
theorem correctnessError_zero (S : LevelledSetup) (lam L : ℕ) (h : ¬ S.Tests lam)
    (C : Σ ℓ, Circuit nandSignature ℓ 1) (μ : Fin C.1 → Bool) :
    (S.correctnessError lam L C μ).succProbability = 0 := by
  classical
  have he : (List.finRange C.1).mapM (fun i => S.enc lam Keys.clear.pk (μ i)) =
      (pure (List.ofFn (fun i => [μ i])) : DrawComp (List (List Bool))) := by
    simp only [LevelledSetup.enc, ite_eq_right h, List.mapM_pure, List.ofFn_eq_map]
  have hp : S.correctnessError lam L C μ = (pure false : ProbComp Bool) := by
    simp only [LevelledSetup.correctnessError, LevelledSetup.keyGen, ite_eq_right h,
      pure_bind, he, Sanity.Levelled.eval_clear_any_key S lam h, LevelledSetup.dec,
      clear_inputs, List.headD_cons, bne_self_eq_false, DrawComp.run, cappedRun,
      OracleComp.interpret_pure]
  rw [hp]
  change (ProbComp.eval (pure false) true).toNNReal = 0
  simp [ProbComp.eval_pure]

private theorem enc_list_support (S : LevelledSetup) (lam : ℕ) (pk : PublicKey)
    (ℓ : ℕ) (μ : Fin ℓ → Bool) (cs : List (List Bool))
    (h : cs ∈ (ProbComp.eval ((List.finRange ℓ).mapM fun i => S.enc lam pk (μ i)).run).support) :
    cs.length = ℓ ∧
      ∀ i : Fin ℓ, cs.getD i [] ∈ (ProbComp.eval (S.enc lam pk (μ i)).run).support := by
  rw [Sanity.Samplers.support_run] at h
  have hall := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ h
  have hlen : cs.length = ℓ := hall.length_eq.symm.trans List.length_finRange
  refine ⟨hlen, fun i => ?_⟩
  have hi : i.val < cs.length := by simpa only [hlen] using i.isLt
  have hi' : i.val < (List.finRange ℓ).length := by simpa only [List.length_finRange] using i.isLt
  have hs := Sanity.Chain.forall₂_getElem hall i.val hi' hi
  rw [List.getElem_finRange] at hs
  rw [List.getD_eq_getElem _ _ hi, Sanity.Samplers.support_run]
  exact hs

private theorem toOuterMeasure_bind_pure_singleton {α β : Type} (P : PMF α) (f : α → β)
    (b : β) :
    (P.bind fun a => PMF.pure (f a)).toOuterMeasure {b} = P.toOuterMeasure {a | f a = b} := by
  change (P.bind (PMF.pure ∘ f)).toOuterMeasure {b} = _
  rw [PMF.bind_pure_comp, PMF.toOuterMeasure_map_apply]
  rfl

/-- Average the fixed-key lane guarantee over fresh ciphertexts, and account for the probability
that KeyGen encounters an exhausted prime sampler. -/
theorem correctnessError_le (lanes : Statements.lem_lanes) (samplers : Statements.lem_samplers)
    (S : LevelledSetup) (hgen : IsLaneCircuitGenerator S.nandGen S.identGen)
    (lam L : ℕ) (h : S.Tests lam) (C : Σ ℓ, Circuit nandSignature ℓ 1)
    (μ : Fin C.1 → Bool) (hdepth : C.2.depth ≤ L) :
    ((S.correctnessError lam L C μ).succProbability : ℝ) ≤
      2 * (L + 1) * ((S.prm lam).Gamma + 1) * Real.exp (-8 * (logLam lam : ℝ) ^ 2) +
      (2 ^ L * Real.exp (-(nuL lam L : ℝ) / 50) + Real.exp (-((S.prm lam).nu : ℝ) / 4)) := by
  classical
  let error : ℝ := 2 ^ L * Real.exp (-(nuL lam L : ℝ) / 50) + Real.exp (-((S.prm lam).nu : ℝ) / 4)
  have herror : 0 ≤ error := by dsimp [error]; positivity
  let keyLaw := ProbComp.eval (S.keyGen lam L).run
  let rest (keys : Keys) : PMF Bool :=
    ProbComp.eval (DrawComp.run do
      let cs ← (List.finRange C.1).mapM fun i => S.enc lam keys.pk (μ i)
      let c' ← S.eval lam keys.evk C cs
      pure (S.dec lam keys.sk c' != C.2.eval nandInterpretation μ 0))
  change (ProbComp.eval (S.correctnessError lam L C μ) true).toReal ≤ _ + error
  rw [LevelledSetup.correctnessError, eval_run_bind]
  change (keyLaw.bind rest true).toReal ≤ _ + error
  rw [← PMF.toOuterMeasure_apply_singleton]
  have hdummy : (keyLaw.toOuterMeasure {k | k.IsDummy}).toReal ≤
      2 * (L + 1) * ((S.prm lam).Gamma + 1) * Real.exp (-8 * (logLam lam : ℝ) ^ 2) := by
    rcases samplers with ⟨_, _, _, _, _, _, _, _, hsampler, _, _, _⟩
    exact hsampler S lam L h.t_ge
  have hstep := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le keyLaw rest
    {k | ¬ k.IsDummy} {true} herror
  have hpre : {k : Keys | ¬ k.IsDummy}ᶜ = {k : Keys | k.IsDummy} := by
    ext k
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
  rw [hpre] at hstep
  refine (hstep ?_).trans (add_le_add_left hdummy error)
  intro keys hkeys hgood
  change ¬ keys.IsDummy at hgood
  obtain ⟨ek, he, -⟩ := (keyGen_shape_of_tests S lam L h keys hkeys).resolve_left (by
    intro hd
    exact hgood (hd.symm ▸ (rfl : Keys.dummy.IsDummy)))
  dsimp only [rest]
  rw [eval_run_bind]
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le _ _ Set.univ {true} herror
    fun cs hcs _ => ?_).trans_eq (by simp)
  obtain ⟨hlen, hc⟩ := enc_list_support S lam keys.pk C.1 μ cs hcs
  rw [eval_run_bind]
  simp only [eval_run_pure, toOuterMeasure_bind_pure_singleton, bne_iff_ne]
  exact (lanes S hgen lam h L keys hkeys hgood ek he C.1 C.2 hdepth μ cs hlen hc).2

end LevelledHE.Lib.Correct

end
