module

public import LevelledHE.Lib.SecurityFill.MaskMachine
import LevelledHE.Lib.Secure.DrawCount
import LevelledHE.Sanity.Chain
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

@[expose] public section

namespace LevelledHE.Lib.CostsAlt

open Cslib Cslib.Crypto Cslib.Probability
open Lib.Security Lib.SecurityAlt Lib.SecurityFill Lib.Secure Lib.EfficiencyAlt
open Lib.SecureAlt (listMapM_congr)

/-- The sentinel modulus place leaves every modulus draw in the mask traversal. -/
theorem maskMachineTable_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : MaskSlot) :
    drawPaillierMachineTable (maskMachinePlan P v L b s).1 =
      drawModulusTable L P.Gamma (.boundary 0) (drawModulus P.t v) (drawModulus P.t v) := by
  rw [drawModulusTable_same]
  unfold drawPaillierMachineTable
  have hb : (List.range (L + 1)).mapM
      (fun i => drawMachineModulus (maskMachinePlan P v L b s).1 (false, i, 0)) =
        (List.range (L + 1)).mapM (fun _ => drawModulus P.t v) := by
    apply listMapM_congr
    intro i hi
    have hne : i ≠ L + 1 := (List.mem_range.mp hi).ne
    simp only [drawMachineModulus, maskMachinePlan, Prod.mk.injEq, true_and, hne, false_and, ite_false]
  have hi : (List.range L).mapM (fun i => (List.range P.Gamma).mapM
      (fun h => drawMachineModulus (maskMachinePlan P v L b s).1 (true, i, h))) =
        (List.range L).mapM (fun _ => (List.range P.Gamma).mapM (fun _ => drawModulus P.t v)) := by
    apply listMapM_congr
    intro i _
    apply listMapM_congr
    intro h _
    simp only [drawMachineModulus, maskMachinePlan, Prod.mk.injEq, Bool.true_eq_false, false_and, ite_false]
  exact congrArg₂ (fun b' i' => do
    let bn ← b'
    let inn ← i'
    pure (bn, inn)) hb hi

private theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) {i n : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hi),
    List.getElem_map, List.getElem_range]

private theorem maskMachineBoundary_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : MaskSlot)
    (table : KeyGenFactorTables) {i : ℕ} (hi : i ≤ L) :
    machineBoundaryModulus (maskPlannedState (maskMachinePlan P v L b s) table).1 i =
      rawTableModulus table.1 table.2 (.boundary i) := by
  have hne : i ≠ L + 1 := (Nat.lt_succ_of_le hi).ne
  simp only [machineBoundaryModulus, maskPlannedState, machinePublicModulus, maskMachinePlan,
    rawTableModulus, factorsAtCode, Prod.mk.injEq, hne, true_and, false_and,
    Bool.false_eq_true, ite_false]

private theorem maskMachineInner_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : MaskSlot)
    (table : KeyGenFactorTables) {i : ℕ} (hi : i < L) (h : ℕ) :
    machineInnerModulus (maskPlannedState (maskMachinePlan P v L b s) table).1 i h =
      rawTableModulus table.1 table.2 (transitionModulusPlace P i h) := by
  have hne : i + 1 ≠ L + 1 := (Nat.succ_lt_succ hi).ne
  rw [rawTableModulus_transition]
  change machinePublicModulus 0 table (false, L + 1, 0) (transitionPlaceCode P.Gamma i h) = _
  by_cases hh : h < P.Gamma
  · simp only [transitionPlaceCode, ite_eq_left hh, machinePublicModulus, factorsAtCode,
      Prod.mk.injEq, Bool.true_eq_false, false_and, ite_false, ite_true]
  · simp only [transitionPlaceCode, ite_eq_right hh, machinePublicModulus, factorsAtCode,
      Prod.mk.injEq, hne, true_and, false_and, Bool.false_eq_true, ite_false]

private theorem maskMachineKeyBits_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : MaskSlot)
    (table : KeyGenFactorTables) {i : ℕ} (hi : i < L)
    (hExp : exponentFromFactors 1 (rawFactorsAt table (.boundary i)) =
      decExp (rawTableModulus table.1 table.2 (.boundary i)) 1) :
    drawMachineKeyBits (maskPlannedState (maskMachinePlan P v L b s) table).1 i =
      drawBodyKeyBits P i (rawTableModulus table.1 table.2 (transitionModulusPlace P i 0))
        (decExpOne (rawTableModulus table.1 table.2 (.boundary i))).testBit
        (ordinaryCipherRule P (s.index P)) := by
  have he : machineKeyExponent (maskPlannedState (maskMachinePlan P v L b s) table).1 i =
      decExpOne (rawTableModulus table.1 table.2 (.boundary i)) := hExp
  unfold drawMachineKeyBits drawBodyKeyBits
  rw [he, maskMachineInner_eq P v L b s table hi]
  refine listMapM_congr _ fun j hj => ?_
  change j ∈ List.range (4 * P.t) at hj
  have hm : machineKeyMode (maskPlannedState (maskMachinePlan P v L b s) table).1 i j =
      (false, decide (keyBitSlot P i j < s.index P)) := by
    unfold machineKeyMode
    change (((List.range L).map fun i' => (List.range (4 * P.t)).map fun j' =>
      (false, decide (keyBitSlot P i' j' < s.index P))).getD i []).getD j (false, false) = _
    rw [getD_map_range _ _ hi, getD_map_range _ _ (List.mem_range.mp hj)]
  rw [hm]
  rfl

private theorem draw_maskTransitionPlan_eq (P : SchemeParams) (i h : ℕ) (s : MaskSlot)
    (N N' e : ℕ) :
    drawPaillierTransition ⟨P.t, e, N, N', maskTransitionPlan P i h s⟩ =
      drawBodyTransition P i h (s.index P) N N' e.testBit (ordinaryCipherRule P (s.index P)) := by
  have hrows : (maskTransitionPlan P i h s).rows.mapM (drawPaillierTransitionRow P.t e) =
      (rList P.toTransitionParams).zipIdx.mapM (fun r =>
        drawHybridMask P r.1 e.testBit (decide (maskSlot P i h r.2 < s.index P))) := by
    rw [maskTransitionPlan, List.mapM_map]
    refine listMapM_congr _ fun r _ => ?_
    simp only [Function.comp_def, drawPaillierTransitionRow]
    by_cases hcut : maskSlot P i h r.2 < s.index P <;>
      simp only [hcut, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        drawTransitionRow, drawHybridMask, drawPaillierUniformRow]
  have hrs : (maskTransitionPlan P i h s).rows.map PaillierTransitionRowPlan.r =
      rList P.toTransitionParams := by
    simp only [maskTransitionPlan, List.map_map, Function.comp_def, List.zipIdx_map_fst]
  have hmons (f : List (List ℕ)) :
      (maskTransitionPlan P i h s).monomials.mapM
        (drawPaillierTransitionMonomial P.t N' (rList P.toTransitionParams) f) =
      drawBodyMonomials P i h N' f (ordinaryCipherRule P (s.index P)) := by
    rw [maskTransitionPlan, drawBodyMonomials, List.mapM_map]
    refine listMapM_congr _ fun p _ => ?_
    simp only [Function.comp_def, drawPaillierTransitionMonomial, ordinaryCipherRule,
      Bool.false_eq_true, ite_false, PaillierSlot.index, monomialValueList_eq_of_finset]
    rfl
  simp only [drawPaillierTransition, drawBodyTransition, drawHybridMasked, bind_assoc, pure_bind,
    hrows, hrs, hmons]

private theorem maskMachineLayer_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : MaskSlot)
    (table : KeyGenFactorTables) {i : ℕ} (hi : i < L)
    (hExp : ∀ place, place.Valid L P.Gamma → ∀ Q, exponentFromFactors Q (rawFactorsAt table place) =
      decExp (rawTableModulus table.1 table.2 place) Q) :
    drawMachineLayer (maskPlannedState (maskMachinePlan P v L b s) table) i =
      drawBodyLayer P i (s.index P) (rawTableModulus table.1 table.2)
        (rawTableModulus table.1 table.2) (ordinaryCipherRule P (s.index P)) := by
  unfold drawMachineLayer drawBodyLayer
  rw [maskMachineKeyBits_eq _ _ _ _ _ _ hi (hExp (.boundary i) hi.le 1)]
  congr 1
  funext bits
  congr 1
  unfold drawMachineTransitions
  refine listMapM_congr _ fun h hh => ?_
  have hh' : h < P.Gamma := List.mem_range.mp hh
  unfold machineTransitionInput
  dsimp only
  rw [maskMachineInner_eq P v L b s table hi, maskMachineInner_eq P v L b s table hi]
  have hplan : (((maskPlannedState (maskMachinePlan P v L b s) table).2.getD i []).getD h default) =
      maskTransitionPlan P i h s := by
    change (((List.range L).map fun i' => (List.range P.Gamma).map fun h' =>
      maskTransitionPlan P i' h' s).getD i []).getD h default = _
    rw [getD_map_range _ _ hi, getD_map_range _ _ hh']
  have he := hExp (.inner i h) ⟨hi, hh'⟩ P.toTransitionParams.Q
  rw [hplan]
  change drawPaillierTransition ⟨P.t, exponentFromFactors P.toTransitionParams.Q
    (rawFactorsAt table (.inner i h)), _, _, _⟩ = _
  rw [he, draw_maskTransitionPlan_eq]

private theorem maskMachineChallenge_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : MaskSlot)
    (table : KeyGenFactorTables) :
    drawMachineChallenge (maskPlannedState (maskMachinePlan P v L b s) table).1 =
      ordinaryCipherRule P (s.index P) .challenge
        (rawTableModulus table.1 table.2 (.boundary 0))
        (halfTurn (rawTableModulus table.1 table.2 (.boundary 0)) b) := by
  have hp : 0 < s.index P := by
    simp only [MaskSlot.index, maskSlot, transitionStart]
    omega
  unfold drawMachineChallenge
  rw [maskMachineBoundary_eq P v L b s table (Nat.zero_le L)]
  simp only [maskPlannedState, maskMachinePlan, drawMachineCipher, Bool.false_eq_true, ite_false,
    ordinaryCipherRule, PaillierSlot.index, hp, decide_true]

/-- With the sampled factor table, the machine draws the hybrid body at the selected mask cut. -/
theorem maskMachineView_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : MaskSlot)
    (table : KeyGenFactorTables)
    (hExp : ∀ place, place.Valid L P.Gamma → ∀ Q,
      exponentFromFactors Q (rawFactorsAt table place) = decExp (rawTableModulus table.1 table.2 place) Q) :
    drawMachineView (maskPlannedState (maskMachinePlan P v L b s) table) =
      drawPaillierBody P L b (s.index P) (rawTableModulus table.1 table.2)
        (rawTableModulus table.1 table.2) (ordinaryCipherRule P (s.index P)) := by
  unfold drawMachineView drawPaillierBody
  rw [maskMachineChallenge_eq]
  congr 1
  funext c
  have hlayers : (List.range L).mapM (drawMachineLayer (maskPlannedState (maskMachinePlan P v L b s) table)) =
      (List.range L).mapM (fun i => drawBodyLayer P i (s.index P) (rawTableModulus table.1 table.2)
        (rawTableModulus table.1 table.2) (ordinaryCipherRule P (s.index P))) := by
    exact listMapM_congr _ fun i hi => maskMachineLayer_eq P v L b s table (List.mem_range.mp hi) hExp
  have hL : (maskPlannedState (maskMachinePlan P v L b s) table).1.shape.layers = L := rfl
  simp only [hL]
  rw [hlayers]
  congr 1
  funext layers
  congr 1
  have hboundary : (List.range (L + 1)).map
      (machineBoundaryModulus (maskPlannedState (maskMachinePlan P v L b s) table).1) =
      (List.range (L + 1)).map (fun i => rawTableModulus table.1 table.2 (.boundary i)) :=
    List.map_congr_left fun i hi =>
      maskMachineBoundary_eq P v L b s table (Nat.le_of_lt_succ (List.mem_range.mp hi))
  have hinner : (List.range L).map (fun i => (List.range P.Gamma).map
      (machineInnerModulus (maskPlannedState (maskMachinePlan P v L b s) table).1 i)) =
      (List.range L).map (fun i => (List.range P.Gamma).map
        (fun j => rawTableModulus table.1 table.2 (transitionModulusPlace P i j))) := by
    apply List.map_congr_left
    intro i hi
    apply List.map_congr_left
    intro j _
    exact maskMachineInner_eq P v L b s table (List.mem_range.mp hi) j
  unfold finishMachineView
  have hGamma : (maskPlannedState (maskMachinePlan P v L b s) table).1.shape.gamma = P.Gamma := rfl
  simp only [hL, hGamma]
  rw [maskMachineBoundary_eq P v L b s table (Nat.zero_le L)]
  change View.mk _ (.key ⟨(List.range (L + 1)).map _, (List.range L).map _, _, _⟩) _ = _
  rw [hboundary, hinner]
  rfl

end LevelledHE.Lib.CostsAlt

end
