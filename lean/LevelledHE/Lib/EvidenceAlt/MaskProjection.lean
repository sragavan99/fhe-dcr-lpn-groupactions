module

public import LevelledHE.Lib.SecurityFill.MaskStep
import LevelledHE.Sanity.Chain
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

@[expose] public section

namespace LevelledHE.Lib.EvidenceAlt

open Cslib Cslib.Crypto Cslib.Probability
open Lib.Security Lib.SecurityFill

private theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) {i n : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hi),
    List.getElem_map, List.getElem_range]

/-- Read the shift at the selected row from its source modulus. -/
def maskViewShift (P : SchemeParams) (s : MaskSlot) (v : View) : List ℕ :=
  match v.evk with
  | .key ek => maskShift P.t ((decExp ((ek.inner.getD s.layer []).getD s.transition 0)
      P.toTransitionParams.Q).testBit)
  | _ => List.replicate (4 * P.t) 0

/-- The shift is mathematically determined by the public source modulus. The machine computes it
using the already sampled factors from the same view. -/
def maskJointOutput (P : SchemeParams) (s : MaskSlot) (v : View) : List Bool × List ℕ :=
  maskOutput s (v, maskViewShift P s v)

private theorem maskViewShift_setChainMask (P : SchemeParams) (s : MaskSlot)
    (v : View) (A : List (List ℕ)) (y : List ℕ) :
    maskViewShift P s (v.setChainMask s.layer s.transition s.primeIndex A y) =
      maskViewShift P s v := by
  rcases v with ⟨pk, evk, c⟩
  cases evk <;> rfl

private theorem maskViewShift_on_aux (S : LevelledSetup) (lam L : ℕ) (b : Bool) (s : MaskSlot)
    (hTests : S.Tests lam) (hs : s.Valid (S.prm lam) L)
    {aux : View × List ℕ} (ha : aux ∈ (drawMaskAux S lam L b s).exactEval.support) :
    maskViewShift (S.prm lam) s aux.1 = aux.2 := by
  classical
  have ha' := Sanity.Chain.mem_supportWith_of_exactEval ha
  let P := S.prm lam
  simp only [drawMaskAux, ite_eq_left hTests, OracleComp.mem_supportWith_bind_iff] at ha'
  obtain ⟨bnd, -, inn, -, hau⟩ := ha'
  cases hb : bnd.mapM id with
  | none =>
    simp only [hb, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hau
    subst aux
    rfl
  | some bs =>
    cases hi : inn.mapM (·.mapM id) with
    | none =>
      simp only [hb, hi, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hau
      subst aux
      rfl
    | some ins =>
      simp only [hb, hi, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hau
      obtain ⟨view, hv, rfl⟩ := hau
      let M := fun i => modOf (bs.getD i (0, 0))
      let Nm := fun i h => if h < P.Gamma then modOf ((ins.getD i []).getD h (0, 0))
        else M (i + 1)
      change view ∈ OracleComp.supportWith (fun _ => Set.univ) (drawMaskAuxAt P L b s M Nm) at hv
      unfold drawMaskAuxAt at hv
      simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hv
      obtain ⟨c, -, layers, -, rfl⟩ := hv
      change maskShift P.t (decExp ((((List.range L).map fun i =>
        (List.range P.Gamma).map (Nm i)).getD s.layer []).getD s.transition 0)
          P.toTransitionParams.Q).testBit = maskShift P.t (decExp (Nm s.layer s.transition)
            P.toTransitionParams.Q).testBit
      rw [getD_map_range _ _ hs.1, getD_map_range _ _ hs.2.1]

/-- Erasing the selected exact hybrid matrix and vector recovers the joint auxiliary law. -/
theorem exactEval_chainHybrid_map_maskJointOutput (S : LevelledSetup) (lam L : ℕ) (b : Bool) (s : MaskSlot)
    (hTests : S.Tests lam) (hs : s.Valid (S.prm lam) L) :
    let P := S.prm lam
    (chainHybrid S lam L b (s.index P)).exactEval.map (maskJointOutput P s) =
      (drawMaskAux S lam L b s).exactEval.map (maskOutput s) := by
  let P := S.prm lam
  have hr := prime_of_mem_transition_rList S lam (s.prime P) (MaskSlot.prime_mem_rList hs)
  let _ : NeZero (s.prime (S.prm lam)) := ⟨hr.ne_zero⟩
  have hc := chainHybrid_eq_maskChallenge lem_samplers S lam L hTests s hs b false
  simp only [MaskSlot.stepCut, Bool.toNat_false, Nat.add_zero] at hc
  change (chainHybrid S lam L b (s.index P)).exactEval.map _ = _
  rw [hc, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure_comp]
  apply PMF.bind_congr_on_support
  intro aux haux
  rw [PMF.map_comp]
  have he : maskViewShift P s aux.1 = aux.2 := maskViewShift_on_aux S lam L b s hTests hs haux
  have hconst : maskJointOutput P s ∘ (fun z : MaskOutput => patchMaskView aux.1 s z.1 z.2) =
      Function.const MaskOutput (maskOutput s aux) := by
    funext z
    simp only [Function.comp_def, maskJointOutput, patchMaskView_eq, maskViewShift_setChainMask,
      he, maskOutput, setChainMask_replace, Function.const]
  rw [hconst, PMF.map_const]
  rfl

theorem maskJointOutput_supported (P : SchemeParams) (s : MaskSlot) (v : View) :
    (maskJointOutput P s v).2.length = 4 * P.t ∧ (∀ z ∈ (maskJointOutput P s v).2, z ≤ 1) ∧
      ∃ u : View, (maskJointOutput P s v).1 = encChainView (u.setChainMask s.layer s.transition s.primeIndex [] []) := by
  refine ⟨?_, ?_, v, rfl⟩
  · change (maskViewShift P s v).length = 4 * P.t
    cases hv : v.evk <;> simp only [maskViewShift, hv, maskShift, List.length_ofFn, List.length_replicate]
  · intro z hz
    change z ∈ maskViewShift P s v at hz
    cases hv : v.evk with
    | key ek =>
      simp only [maskViewShift, hv, maskShift] at hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      split <;> decide
    | empty | zero =>
      simp only [maskViewShift, hv] at hz
      rw [(List.mem_replicate.mp hz).2]
      decide

end LevelledHE.Lib.EvidenceAlt

end
