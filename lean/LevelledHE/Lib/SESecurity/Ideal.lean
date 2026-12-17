module

public import LevelledHE.Lib.SESecurity.ChainLaw
public import LevelledHE.Lib.SESecurity.RangeLaws
public import LevelledHE.Statements.lem_se_chain
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Probability SE
open scoped ENNReal

private theorem exact_drawRange_eq_uniformRange_all (hs : LevelledHE.Statements.lem_se_samplers)
    {t : ℕ} (ht : 64 ≤ t) (m : ℕ) :
    SE.DrawComp.exactEval (SE.drawRange t m) = uniformRange m := by
  by_cases hm : 2 ≤ m
  · exact (hs.2.2.1 t m ht hm).2.2
  · have m01 : m = 0 ∨ m = 1 := by omega
    rcases m01 with rfl | rfl
    · simp [SE.drawRange, uniformRange, SE.DrawComp.exactEval, exactRun]
    · have hne : (Finset.range 1).Nonempty := ⟨0, by simp⟩
      simp only [SE.drawRange, le_refl, ite_true, uniformRange, dite_eq_left hne, SE.DrawComp.exactEval,
        exactRun, OracleComp.evalWith_pure]
      ext n
      simp [PMF.pure_apply, PMF.uniformOfFinset_apply]

/-- The exact continuation of a genuine setup is the full hybrid at that setup. -/
theorem exact_chainViewFromSetup_map (hs : LevelledHE.Statements.lem_se_samplers)
    (p : SE.SchemeParams) (L N gamma : ℕ) (b : Bool) (ht : 64 ≤ p.t) :
    ((chainViewFromSetup p L b (some (N, baseFromSeed N gamma))).exactEval).map
      (encLevelledView (levelledViewWidth p L)) = levelledHybridAt p L b (p.U L) N gamma := by
  rw [chainViewFromSetup, SE.DrawComp.exactEval, exactRun, evalWith_sampleChain]
  change (sampleChain p L (p.U L) b (SE.dictionaryList p.toTransitionParams) N (baseFromSeed N gamma)
    ((SE.drawBits p.ell).exactEval) (fun m => (SE.drawRange p.t m).exactEval)).map _ = _
  rw [exact_drawBits_eq_uniformRange,
    show (fun m => (SE.drawRange p.t m).exactEval) = uniformRange from
      funext (exact_drawRange_eq_uniformRange_all hs ht)]
  rfl

/-- In the zero hybrid every pair comes from the random law, so the challenge
plaintext does not affect the computation. -/
theorem levelledHybridLaw_zero (P : PrimeSampler) (lam L : ℕ) (ht : SE.SetupTests lam)
    (htP : (SE.params lam).t ∈ P.lengths) :
    levelledHybridLaw P lam L false 0 = levelledHybridLaw P lam L true 0 := by
  have htest : paramsTestsPass lam = true := decide_eq_true ht
  simp only [levelledHybridLaw, htest, htP, true_and, ite_true, levelledHybridAt, sampleChain,
    Nat.not_lt_zero, ite_false]

/-- Replacing independent draws in a traversal adds their statistical errors,
as in the list case of Part I's `LevelledHE.Lib.FHE.close_draw_mapM`. -/
private theorem closeTo_mapM_on {α β : Type} (sites : List α) (p q : α → PMF β) (ε : ℝ≥0∞)
    (h : ∀ i ∈ sites, CloseTo (p i) (q i) ε) :
    CloseTo (sites.mapM p) (sites.mapM q) (sites.length * ε) := by
  induction sites with
  | nil => simp [PMF.monad_pure_eq_pure]
  | cons i sites ih =>
    have hrest := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    rw [List.mapM_cons, List.mapM_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm]
    exact (h i List.mem_cons_self).bind fun a _ =>
      hrest.bind_left (fun xs => PMF.pure (a :: xs))

private theorem closeTo_sampleChain_full (p : SE.SchemeParams) (L N g : ℕ) (b : Bool)
    (exp : PMF ℕ) (below exactBelow : ℕ → PMF ℕ) (ε : ℝ≥0∞)
    (h : CloseTo (below (N ^ 2)) (exactBelow (N ^ 2)) ε) :
    CloseTo (sampleChain p L (p.U L) b (SE.dictionaryList p.toTransitionParams) N g exp below)
      (sampleChain p L (p.U L) b (SE.dictionaryList p.toTransitionParams) N g exp exactBelow)
      (p.U L * ε) := by
  simp only [sampleChain, PMF.monad_bind_eq_bind]
  apply CloseTo.bind_right
  intro x _
  let drawAt (range : ℕ → PMF ℕ) (row : ChainPosition × ℕ) : PMF SE.Pair := do
    if row.2 < p.U L then
      let rho ← range (N ^ 2)
      let μ := row.1.plaintext (SE.dictionaryList p.toTransitionParams) N b x
      pure (encryptPair N g ((x.map (publicPower N g)).getD row.1.keyIndex 0) μ rho)
    else
      let r ← range (N ^ 2)
      let s ← range (N ^ 2)
      let a ← range N
      pure (seddhRandomPairAt N g r s a)
  have hp := closeTo_mapM_on ((chainPositions p.J (p.M L)).zipIdx)
    (drawAt below) (drawAt exactBelow) ε (fun (pos, i) hi => by
      have hi' := (List.mem_zipIdx hi).2.1
      rw [length_chainPositions, Nat.zero_add] at hi'
      change i < p.U L at hi'
      simp only [drawAt, ite_eq_left hi', PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      exact h.bind_left _)
  rw [List.length_zipIdx, length_chainPositions] at hp
  exact hp.bind_left _

/-- Once the modulus and base have been fixed, the only statistical loss comes
from one capped randomizer at each honest pair position. -/
theorem closeTo_chainViewFromSetup_of_modulus (hs : LevelledHE.Statements.lem_se_samplers)
    (p : SE.SchemeParams) (L N g : ℕ) (b : Bool) (ht : 64 ≤ p.t) (hN : IsModulus p.t N) :
    CloseTo (ProbComp.eval (chainViewFromSetup p L b (some (N, g))).run)
      (chainViewFromSetup p L b (some (N, g))).exactEval
      (ENNReal.ofReal (p.U L * rangeDrawError p.t)) := by
  rw [chainViewFromSetup, SE.DrawComp.run, SE.DrawComp.exactEval, exactRun, Lib.Samplers.eval_cappedRun,
    evalWith_sampleChain, evalWith_sampleChain]
  have hN' := one_lt_of_isModulus hN
  have hN2 : 2 ≤ N ^ 2 := by nlinarith
  have hb := capped_drawBits_eq_uniformRange p.ell
  have he := exact_drawBits_eq_uniformRange p.ell
  simp only [SE.DrawComp.run, Lib.Samplers.eval_cappedRun] at hb
  simp only [SE.DrawComp.exactEval, exactRun] at he
  rw [hb, he, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  apply closeTo_sampleChain_full
  have h := closeTo_capped_drawRange_uniformRange hs ht hN2
  rw [← (hs.2.2.1 p.t (N ^ 2) ht hN2).2.2] at h
  simpa only [SE.DrawComp.run, Lib.Samplers.eval_cappedRun, SE.DrawComp.exactEval, exactRun] using h

/-- At passing tests and on the sampler's domain, the exact view is the ideal law. -/
theorem exact_levelledView_map_eq_ideal (hChain : LevelledHE.Statements.lem_se_chain)
    (hSamplers : LevelledHE.Statements.lem_se_samplers)
    (P : PrimeSampler) (lam L : ℕ) (b : Bool)
    (ht : SE.SetupTests lam) (htP : (SE.params lam).t ∈ P.lengths) :
    (exactLevelledView P lam L b).map (encLevelledView (levelledViewWidth (SE.params lam) L)) =
      idealLevelledView P lam L b := by
  have htest : paramsTestsPass lam = true := decide_eq_true ht
  rw [(hChain P lam L b ht).2.2.2.2 htP]
  simp only [idealLevelledView, levelledHybridLaw, htest, htP, and_self, ite_true, exactChainViewAt,
    PMF.map_bind]
  congr 1
  funext pair
  obtain ⟨N, gamma⟩ := pair
  exact exact_chainViewFromSetup_map hSamplers (SE.params lam) L N gamma b ht.t_ge

/-- Replacing setup by the exact conditioned modulus and uniform seed costs
`setupError`. Replacing the remaining capped range draws costs `U * rangeDrawError`. -/
theorem closeTo_levelledViewLaw_ideal (hChain : LevelledHE.Statements.lem_se_chain)
    (hSamplers : LevelledHE.Statements.lem_se_samplers)
    (P : PrimeSampler) (lam L : ℕ) (b : Bool)
    (ht : SE.SetupTests lam) (htP : (SE.params lam).t ∈ P.lengths) :
    let p := SE.params lam
    CloseTo (levelledViewLaw P lam L b) (idealLevelledView P lam L b)
      (ENNReal.ofReal (setupError P p.t + p.U L * rangeDrawError p.t)) := by
  let p := SE.params lam
  have htest : paramsTestsPass lam = true := decide_eq_true ht
  let withBase (o : Option (ℕ × ℕ)) := o.map fun (N, gamma) => (N, baseFromSeed N gamma)
  let run (o : Option (ℕ × ℕ)) := (chainViewFromSetup p L b (withBase o)).run.eval
  let exactRun' (o : Option (ℕ × ℕ)) := (chainViewFromSetup p L b (withBase o)).exactEval
  have hsetup :
      CloseTo (ProbComp.eval (drawSetup P p.t)) ((exactSetupLaw P p.t).map some)
        (ENNReal.ofReal (setupError P p.t)) := (hSamplers.2.2.2.2 P p.t ht.t_ge htP).2
  have hclose := hsetup.bind (f := run) (g := exactRun') (δ := ENNReal.ofReal (p.U L * rangeDrawError p.t))
    (fun o ho => by
      rw [PMF.mem_support_map_iff] at ho
      obtain ⟨⟨N, gamma⟩, hNg, rfl⟩ := ho
      exact closeTo_chainViewFromSetup_of_modulus hSamplers p L N (baseFromSeed N gamma)
        b ht.t_ge (isModulus_of_exact_setup hSamplers P ht.t_ge htP hNg))
  have h := hclose.map (encLevelledView (levelledViewWidth p L))
  rw [← ENNReal.ofReal_add (setupError_nonneg P htP)
    (mul_nonneg (by positivity) (rangeDrawError_nonneg _))] at h
  rw [← exact_levelledView_map_eq_ideal hChain hSamplers P lam L b ht htP]
  rw [(hChain P lam L b ht).2.2.2.2 htP]
  simp only [levelledViewLaw, htest, ite_true, (hChain P lam L b ht).2.2.2.1,
    chainViewAt, drawModulusAndBase, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def, exactChainViewAt]
  simpa only [run, exactRun', withBase, PMF.bind_map, Function.comp_def, Option.map_some] using h

end LevelledHE.Lib.SESecurity

end
