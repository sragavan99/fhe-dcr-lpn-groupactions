module

public import LevelledHE.Statements.lem_se_hybrid_step
public import LevelledHE.Lib.SESecurity.HybridCompose
import LevelledHE.Lib.SEParamsAlt.HybridFinal
import LevelledHE.Lib.SECycle.ExactView

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability SE Lib.SESecurity Lib.SEParamsAlt

set_option maxHeartbeats 1600000 in
/-- Section 10, exact and capped draws in the one-sample simulator. Replace the
non-target range draws, identify the planted pair in each exact hybrid, and pay
at most three capped-draw errors per non-target position. -/
private theorem chain_step_laws (P : PrimeSampler) (lam L j : ℕ) (b : Bool)
    (ht : SE.SetupTests lam) (htP : (SE.params lam).t ∈ P.lengths)
    (hj : 1 ≤ j) (hj' : j ≤ (SE.params lam).U L) :
    let p := SE.params lam
    let simulate (X : PMF (List Bool)) :=
      X.bind fun word => (PMF.uniformOfFintype (Fin (chainStepCoinCount p L) → Bool)).map fun tape =>
        simulateChainStep p L j b (SE.dictionaryList p.toTransitionParams) word (List.ofFn tape)
    let err := ENNReal.ofReal (3 * (p.U L - 1 : ℕ) * rangeDrawError p.t)
    CloseTo (simulate (seddhReal P seT p.ell)) (levelledHybridLaw P lam L b j) err ∧
      CloseTo (simulate (seddhRandom P seT p.ell)) (levelledHybridLaw P lam L b (j - 1)) err := by
  dsimp only
  let p := SE.params lam
  have htpos : 0 < (SE.params lam).t := by
    have h := ht.t_ge
    omega
  have hell : (SE.params lam).ell ≤ 4 * (SE.params lam).t := by
    have h := ht.arity_le
    omega
  let S : SimulatorContext := ⟨p, L, j, b, htpos, hell, hj, hj'⟩
  have htEntry : seT S.p.ell = S.p.t := Lib.SECycle.params_seT_of_tests ht
  let input (z : Bool) := if z then seddhRandom P seT S.p.ell else seddhReal P seT S.p.ell
  have hStep (z : Bool) : CloseTo
      ((input z).bind fun word => (PMF.uniformOfFintype (Tape (chainStepCoinCount p L))).map fun tape =>
        simulateChainStep p L j b (SE.dictionaryList p.toTransitionParams) word (List.ofFn tape))
      (levelledHybridLaw P lam L b (if z then j - 1 else j))
      (ENNReal.ofReal (3 * (p.U L - 1 : ℕ) * rangeDrawError p.t)) := by
    have hSupport : (input z).support ⊆
        (seddhReal P seT S.p.ell).support ∪ (seddhRandom P seT S.p.ell).support := by
      cases z
      · exact fun _ h => Or.inl h
      · exact fun _ h => Or.inr h
    have hTape := chainStep_tapeLaw_bind S P htEntry htP (input z) hSupport
    change _ = chainStepEncodedLaw S (reservedDraw S.p.t) (input z) at hTape
    have hClose := chainStepEncodedLaw_close S P lam rfl ht htP z
    change CloseTo (chainStepEncodedLaw S (reservedDraw S.p.t) (input z))
      (chainStepEncodedLaw S uniformRange (input z)) _ at hClose
    rwa [← hTape, chainStepEncodedLaw_eq_hybrid S P lam rfl ht htP z] at hClose
  exact ⟨hStep false, hStep true⟩

set_option maxHeartbeats 1600000 in
theorem lem_se_hybrid_step : Statements.lem_se_hybrid_step := by
  intro P lam L j b ht
  dsimp only
  intro htP hj hj'
  let p := SE.params lam
  let n := 20 * p.t
  let c := chainStepCoinCount p L
  let realLaw := seddhReal P seT p.ell
  let randomLaw := seddhRandom P seT p.ell
  let e : ℝ := 3 * (p.U L - 1 : ℕ) * rangeDrawError p.t
  obtain ⟨Sim, hSize, hSim⟩ := exists_supported_chain_step P lam L j b ht htP hj hj'
  let run (word : List Bool) (tape : Fin c → Bool) :=
    List.ofFn (Sim.eval (Fin.append (fun i => word.getD i.val false) tape))
  let sim (X : PMF (List Bool)) := X.bind fun word => (PMF.uniformOfFintype (Fin c → Bool)).map (run word)
  let spec (X : PMF (List Bool)) :=
    X.bind fun word => (PMF.uniformOfFintype (Fin c → Bool)).map fun tape =>
      simulateChainStep p L j b (SE.dictionaryList p.toTransitionParams) word (List.ofFn tape)
  change n + c + 2 * Sim.size + 4 ≤ simulatorGateBudget p L at hSize
  change ∀ word ∈ realLaw.support ∪ randomLaw.support, ∀ tape : Fin c → Bool,
    run word tape = simulateChainStep p L j b (SE.dictionaryList p.toTransitionParams) word
      (List.ofFn tape) at hSim
  have hLaw (X : PMF (List Bool)) (hX : X.support ⊆ realLaw.support ∪ randomLaw.support) :
      sim X = spec X := by
    unfold sim spec
    apply PMF.bind_congr_on_support
    intro word hs
    apply PMF.map_congr_on_support
    intro tape _
    exact hSim word (hX hs) tape
  have hWidth (word : List Bool) (hw : word ∈ realLaw.support ∪ randomLaw.support) :
      word.length = n := by
    calc
      word.length = 20 * seT p.ell :=
        length_of_mem_seddhSupport (P := P) (tOf := seT) (ell := p.ell) (word := word) hw
      _ = n := congrArg (fun t : ℕ => 20 * t) (Lib.SECycle.params_seT_of_tests (lam := lam) ht)
  obtain ⟨hReal, hRandom⟩ := chain_step_laws P lam L j b ht htP hj hj'
  change CloseTo (spec realLaw) _ (ENNReal.ofReal e) at hReal
  change CloseTo (spec randomLaw) _ (ENNReal.ofReal e) at hRandom
  rw [← hLaw realLaw (fun _ h => Or.inl h)] at hReal
  rw [← hLaw randomLaw (fun _ h => Or.inr h)] at hRandom
  refine ⟨Sim, (show Sim.size ≤ simulatorGateBudget p L by omega), hSim, hReal, hRandom, ?_⟩
  intro D
  have he : 0 ≤ e := mul_nonneg (by positivity) (rangeDrawError_nonneg _)
  have hCompose := compose_hybrid_simulator (n := n) (c := c)
    (k := levelledViewWidth p L) (budget := simulatorGateBudget p L) Sim hSize
    realLaw randomLaw (levelledHybridLaw P lam L b j)
    (levelledHybridLaw P lam L b (j - 1)) hWidth e he D hReal hRandom
  have hErr : 2 * e = 6 * (p.U L - 1 : ℕ) * rangeDrawError p.t := by dsimp only [e]; ring
  dsimp only at hCompose
  rw [hErr] at hCompose
  exact hCompose

end LevelledHE

end
