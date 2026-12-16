module

public import LevelledHE.Lib.SecurityFill.Format
public import LevelledHE.Lib.Security.MaskChain
public import LevelledHE.Proofs.lem_samplers
import LevelledHE.Sanity.Chain
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.SecurityFill

open Cslib Cslib.Probability Lib.Security
open scoped ENNReal

/-- The prescribed mask output with its blank public view and the shift from the same draw. -/
def maskOutput (s : MaskSlot) (aux : View × List ℕ) : List Bool × List ℕ :=
  (encChainView (aux.1.setChainMask s.layer s.transition s.primeIndex [] []), aux.2)

private theorem maskShift_supported (t : ℕ) (x : ℕ → Bool) :
    (maskShift t x).length = 4 * t ∧ ∀ z ∈ maskShift t x, z ≤ 1 := by
  refine ⟨List.length_ofFn, ?_⟩
  intro z hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  cases x i <;> decide

theorem maskAux_shift_supported (S : LevelledSetup) (lam L : ℕ) (b : Bool) (s : MaskSlot)
    (aux : View × List ℕ) (ha : aux ∈ (drawMaskAux S lam L b s).run.eval.support) :
    aux.2.length = 4 * (S.prm lam).t ∧ ∀ z ∈ aux.2, z ≤ 1 := by
  classical
  have ha' := Sanity.Chain.mem_supportWith_of_run ha
  let P := S.prm lam
  have hzero : (List.replicate (4 * P.t) (0 : ℕ)).length = 4 * P.t ∧
      ∀ z ∈ List.replicate (4 * P.t) (0 : ℕ), z ≤ 1 := by
    refine ⟨List.length_replicate, fun z hz => ?_⟩
    rw [(List.mem_replicate.mp hz).2]
    decide
  by_cases ht : S.Tests lam
  · simp only [drawMaskAux, ite_eq_left ht, OracleComp.mem_supportWith_bind_iff] at ha'
    obtain ⟨bnd, -, inn, -, hau⟩ := ha'
    cases hb : bnd.mapM id with
    | none =>
      simp only [hb, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hau
      subst aux
      exact hzero
    | some bs =>
      cases hi : inn.mapM (·.mapM id) with
      | none =>
        simp only [hb, hi, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hau
        subst aux
        exact hzero
      | some ins =>
        simp only [hb, hi, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
          Set.mem_singleton_iff] at hau
        obtain ⟨view, _, rfl⟩ := hau
        exact maskShift_supported _ _
  · simp only [drawMaskAux, ite_eq_right ht, OracleComp.supportWith_pure, Set.mem_singleton_iff] at ha'
    subst aux
    exact hzero

/-- Reinsert the mask challenge into the exact auxiliary law to recover the direct hybrid. -/
theorem chainHybridWord_eq_maskExperiment (S : LevelledSetup) (lam L : ℕ) (b : Bool)
    (s : MaskSlot) (hTests : S.Tests lam) (hs : s.Valid (S.prm lam) L)
    [NeZero (s.prime (S.prm lam))] (kept : Bool) (format : List Bool → List Bool)
    (hFormat :
      let P := S.prm lam
      let r := s.prime P
      ∀ v (A : Matrix (Fin (4 * P.t)) (Fin (P.d r)) (ZMod r)) (y : Fin (4 * P.t) → ZMod r),
        format (encMaskInput r (4 * P.t) (P.d r) (encChainView v, A, y)) =
          encChainView (v.setChainMask s.layer s.transition s.primeIndex
            (List.ofFn fun i => List.ofFn fun j => (A i j).val) (List.ofFn fun i => (y i).val))) :
    let P := S.prm lam
    let r := s.prime P
    let sim := (drawMaskAux S lam L b s).exactEval.map (maskOutput s)
    chainHybridWord S lam L b (s.stepCut P kept) =
      (if kept then maskRealWord r (4 * P.t) (P.d r) (P.tau r) (P.w r) sim
       else maskRandomWord r (4 * P.t) (P.d r) sim).map format := by
  dsimp only
  rw [chainHybridWord, chainHybrid_eq_maskChallenge lem_samplers S lam L hTests s hs b kept]
  have hencode : Lib.Secure.encodeView = encChainView := rfl
  simp only [hencode]
  cases kept <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, maskRealWord, maskRandomWord,
      PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, maskChallengeLaw, maskOutputLaw,
      maskOutput, patchMaskView_eq, maskOutputOfField, hFormat, setChainMask_replace]

/-- Any simulator close to the joint law of the masked auxiliary view and shift gives
the same bound on the correctly reformatted real and random hybrid experiments. -/
theorem closeTo_maskFormatter (S : LevelledSetup) (lam L : ℕ) (b : Bool) (s : MaskSlot)
    (hTests : S.Tests lam) (hs : s.Valid (S.prm lam) L) [NeZero (s.prime (S.prm lam))]
    (kept : Bool) (format : List Bool → List Bool) (sim : PMF (List Bool × List ℕ)) {ε : ℝ≥0∞}
    (hSim : CloseTo ((drawMaskAux S lam L b s).exactEval.map (maskOutput s)) sim ε)
    (hFormat :
      let P := S.prm lam
      let r := s.prime P
      ∀ v (A : Matrix (Fin (4 * P.t)) (Fin (P.d r)) (ZMod r)) (y : Fin (4 * P.t) → ZMod r),
        format (encMaskInput r (4 * P.t) (P.d r) (encChainView v, A, y)) =
          encChainView (v.setChainMask s.layer s.transition s.primeIndex
            (List.ofFn fun i => List.ofFn fun j => (A i j).val) (List.ofFn fun i => (y i).val))) :
    let P := S.prm lam
    let r := s.prime P
    CloseTo (chainHybridWord S lam L b (s.stepCut P kept))
      ((if kept then maskRealWord r (4 * P.t) (P.d r) (P.tau r) (P.w r) sim
       else maskRandomWord r (4 * P.t) (P.d r) sim).map format) ε := by
  dsimp only
  rw [chainHybridWord_eq_maskExperiment S lam L b s hTests hs kept format hFormat]
  apply CloseTo.map
  cases kept
  · exact hSim.bind_left _
  · exact hSim.bind_left _

end LevelledHE.Lib.SecurityFill

end
