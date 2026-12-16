module

public import LevelledHE.Lib.GCycleAlt.TrialBasis
public import LevelledHE.Lib.GTransition.RegisterSwap
public import LevelledHE.Lib.GTransition.TrialSupport
public import LevelledHE.Lib.GTransition.RegisterFactors
public import LevelledHE.Lib.GSetupAlt.HadamardTest

@[expose] public section

namespace LevelledHE.Lib.GCycleAlt

open G P2 Cslib.Quantum Lib.GTransition Matrix
open G.TransitionArithmetic (swapRegisters)

private theorem pairDensity_reindex {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : Y ≃ X) (a b : X) (h : a ≠ b) :
    (pairDensity a b h).reindex e =
      pairDensity (e.symm a) (e.symm b) (fun he => h (e.symm.injective he)) := by
  apply Subtype.ext
  ext x y
  change (pairDensity a b h).val (e x) (e y) = _
  simp only [pairDensity_entry, ← e.eq_symm_apply]

private theorem pairDensity_tensor_basis {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (e : Y ≃ X × Z) (a b : X) (r : Z) (h : a ≠ b) :
    ((pairDensity a b h).tensor (Density.basis r)).reindex e =
      pairDensity (e.symm (a, r)) (e.symm (b, r))
        (fun he => h (congrArg Prod.fst (e.symm.injective he))) := by
  classical
  apply Subtype.ext
  ext x y
  change (pairDensity a b h).val (e x).1 (e y).1 * (Density.basis r).val (e x).2 (e y).2 = _
  rw [pairDensity_entry, Sanity.P2.Quantum.basis_entry, pairDensity_entry]
  simp only [e.eq_symm_apply, Prod.ext_iff]
  have he :
      ((e x).2 = r ∧ (e y).2 = r) ∧ ((e x).1 = a ∨ (e x).1 = b) ∧ ((e y).1 = a ∨ (e y).1 = b) ↔
        ((e x).1 = a ∧ (e x).2 = r ∨ (e x).1 = b ∧ (e x).2 = r) ∧
        ((e y).1 = a ∧ (e y).2 = r ∨ (e y).1 = b ∧ (e y).2 = r) := by tauto
  simp only [mul_ite, mul_one, mul_zero, ← ite_and, he]

private theorem tensor_placement_reindex {k n : ℕ} (wires : Fin k ↪ Fin n)
    (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin k))
    (inside : ∀ i, p (wires i) = wires (q i))
    (outside : ∀ j, (¬∃ i, wires i = j) → p j = j)
    (localState : Density (QWord k)) (rest : Density (OutsideWires wires)) :
    ((localState.tensor rest).reindex (splitEquiv wires)).reindex (wordPermutation p).symm =
      (((localState.reindex (wordPermutation q).symm).tensor rest).reindex (splitEquiv wires)) := by
  have hfst (w : QWord n) :
      (splitEquiv wires ((wordPermutation p).symm w)).1 =
        (wordPermutation q).symm ((splitEquiv wires w).1) := by
    funext i
    change w (p (wires i)) = w (wires (q i))
    rw [inside]
  have hsnd (w : QWord n) :
      (splitEquiv wires ((wordPermutation p).symm w)).2 = (splitEquiv wires w).2 := by
    funext i
    change w (p i.val) = w i.val
    rw [outside i.val i.property]
  apply Subtype.ext
  ext x y
  change localState.val (splitEquiv wires ((wordPermutation p).symm x)).1
      (splitEquiv wires ((wordPermutation p).symm y)).1 *
    rest.val (splitEquiv wires ((wordPermutation p).symm x)).2
      (splitEquiv wires ((wordPermutation p).symm y)).2 =
    localState.val ((wordPermutation q).symm (splitEquiv wires x).1)
      ((wordPermutation q).symm (splitEquiv wires y).1) * rest.val (splitEquiv wires x).2 (splitEquiv wires y).2
  rw [hfst, hfst, hsnd, hsnd]

private abbrev coreSize := phaseRunQubits
private abbrev testsSize := trialTestQubits
private abbrev proposalSize (b : ℕ) := b ^ 2 * actorAttemptQubits b
private abbrev testStart (b width : ℕ) := coreSize b width + proposalSize b
private abbrev jointSize (b width : ℕ) := coreSize b width + testsSize b

private def jointWires (b width : ℕ) : Fin (jointSize b width) ↪ Fin (rawTrialQubits b width) :=
  Fin.Embedding.append (x := trialCoreWires b width) (y := trialTestWires b width)
    (Set.disjoint_range_iff.mpr (by
      intro i j h
      have hv := congrArg Fin.val h
      change i.val = coreSize b width + (proposalSize b + j.val) at hv
      have hi := i.isLt
      omega))

private abbrev innerCore (b width : ℕ) : Fin (coreSize b width) ↪ Fin (jointSize b width) :=
  Fin.castAddEmb (testsSize b)

private abbrev innerTests (b width : ℕ) : Fin (testsSize b) ↪ Fin (jointSize b width) :=
  Fin.natAddEmb (coreSize b width)

private def innerReadout (b width : ℕ) : Fin (1 + testsSize b) ↪ Fin (jointSize b width) :=
  Fin.Embedding.append
    (x := oneWire (innerCore b width (phaseRunWire b width)))
    (y := innerTests b width)
    (Set.disjoint_range_iff.mpr (by
      intro i j h
      have hv := congrArg Fin.val h
      change 0 = coreSize b width + j.val at hv
      have hp := (phaseRunWire b width).isLt
      change 0 < coreSize b width at hp
      omega))

private theorem innerCore_joint (b width : ℕ) :
    (innerCore b width).trans (jointWires b width) = trialCoreWires b width := by
  apply Function.Embedding.ext
  intro i
  simp only [Function.Embedding.trans_apply, jointWires, Fin.Embedding.coe_append, Fin.coe_castAddEmb, Fin.append_left]

private theorem innerTests_joint (b width : ℕ) :
    (innerTests b width).trans (jointWires b width) = trialTestWires b width := by
  apply Function.Embedding.ext
  intro i
  exact Fin.append_right _ _ i

private theorem innerReadout_joint (b width : ℕ) :
    (innerReadout b width).trans (jointWires b width) = trialReadoutWires b width := by
  apply Function.Embedding.ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hj : j = 0 := Fin.eq_zero j
    subst j
    rw [trialReadoutWires_control]
    simp only [Function.Embedding.trans_apply, innerReadout, Fin.Embedding.coe_append, Fin.append_left]
    have e := congrFun (congrArg DFunLike.coe (innerCore_joint b width)) (phaseRunWire b width)
    exact e
  · have ha := congrFun (congrArg DFunLike.coe (innerTests_joint b width)) j
    have hb := congrFun (congrArg DFunLike.coe (trialReadoutWires_tests b width)) j
    change (jointWires b width) (Fin.append (oneWire (innerCore b width (phaseRunWire b width)))
      (innerTests b width) (Fin.natAdd 1 j)) = _
    rw [Fin.append_right]
    exact ha.trans hb.symm

private theorem globalBounds (b width : ℕ) :
    1 + b ≤ rawTrialQubits b width ∧ testStart b width + 1 + b ≤ rawTrialQubits b width ∧
      1 + b ≤ testStart b width + 1 := by
  simp only [rawTrialQubits, testStart, proposalSize, coreSize, phaseRunQubits, trialTestQubits]
  omega

private theorem localBounds (b width : ℕ) :
    1 + b ≤ jointSize b width ∧ coreSize b width + 1 + b ≤ jointSize b width ∧
      1 + b ≤ coreSize b width + 1 := by
  simp only [jointSize, coreSize, testsSize, phaseRunQubits, trialTestQubits]
  omega

private def globalSwap (b width : ℕ) : Equiv.Perm (Fin (rawTrialQubits b width)) :=
  swapWirePerm (first := 1) (second := testStart b width + 1) (width := b) (globalBounds b width).1 (globalBounds b width).2.1 (Or.inl (globalBounds b width).2.2)

private def localSwap (b width : ℕ) : Equiv.Perm (Fin (jointSize b width)) :=
  swapWirePerm (first := 1) (second := coreSize b width + 1) (width := b) (localBounds b width).1 (localBounds b width).2.1 (Or.inl (localBounds b width).2.2)

private theorem jointWires_value (b width : ℕ) (i : Fin (jointSize b width)) :
    (jointWires b width i).val = if i.val < coreSize b width then i.val else proposalSize b + i.val := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [jointWires, Fin.Embedding.coe_append, Fin.append_left, Fin.val_castAdd, ite_eq_left j.isLt]
    rfl
  · simp only [jointWires, Fin.Embedding.coe_append, Fin.append_right, Fin.val_natAdd]
    rw [ite_eq_right (by omega)]
    change coreSize b width + (proposalSize b + j.val) = proposalSize b + (coreSize b width + j.val)
    omega

private theorem globalSwap_inside (b width : ℕ) (i : Fin (jointSize b width)) :
    globalSwap b width (jointWires b width i) = jointWires b width (localSwap b width i) := by
  apply Fin.ext
  have hcore : 1 + b ≤ coreSize b width := by simp only [coreSize, phaseRunQubits]; omega
  have hj := jointWires_value b width i
  have hstart : testStart b width = coreSize b width + proposalSize b := rfl
  by_cases hf : 1 ≤ i.val ∧ i.val < 1 + b
  · have hlocal :
        (localSwap b width i).val = coreSize b width + 1 + (i.val - 1) :=
      swapWirePerm_first _ _ _ _ hf
    rw [globalSwap, swapWirePerm_first, jointWires_value, jointWires_value,
      hlocal, ite_eq_left (by omega), ite_eq_right (by omega)]
    · omega
    · rw [hj, ite_eq_left (by omega)]; exact hf
  · by_cases hs : coreSize b width + 1 ≤ i.val ∧ i.val < coreSize b width + 1 + b
    · have hlocal :
          (localSwap b width i).val = 1 + (i.val - (coreSize b width + 1)) :=
        swapWirePerm_second _ _ _ _ hs
      rw [globalSwap, swapWirePerm_second, jointWires_value, jointWires_value,
        hlocal, ite_eq_right (by omega), ite_eq_left (by omega)]
      · omega
      · rw [hj, ite_eq_right (by omega)]; omega
    · have hlocal : localSwap b width i = i := swapWirePerm_outside _ _ _ _ hf hs
      rw [hlocal, globalSwap]
      apply congrArg Fin.val
      refine swapWirePerm_outside _ _ _ _ ?_ ?_
      · rw [hj]
        split <;> omega
      · rw [hj]
        split <;> omega

private theorem globalSwap_outside (b width : ℕ) (j : Fin (rawTrialQubits b width))
    (h : ¬∃ i, jointWires b width i = j) : globalSwap b width j = j := by
  have hsize : rawTrialQubits b width = jointSize b width + proposalSize b := by
    simp only [rawTrialQubits, jointSize, coreSize, testsSize, proposalSize]
    omega
  have hstart : testStart b width = coreSize b width + proposalSize b := rfl
  have hcore : coreSize b width ≤ j.val := by
    by_contra hn
    have hi : j.val < jointSize b width := by simp only [jointSize]; omega
    apply h
    refine ⟨⟨j.val, hi⟩, Fin.ext ?_⟩
    rw [jointWires_value, ite_eq_left (show j.val < coreSize b width by omega)]
  have htest : j.val < testStart b width := by
    by_contra hn
    have hi : j.val - proposalSize b < jointSize b width := by
      have hl := j.isLt
      omega
    apply h
    refine ⟨⟨j.val - proposalSize b, hi⟩, Fin.ext ?_⟩
    rw [jointWires_value, ite_eq_right (show ¬j.val - proposalSize b < coreSize b width by omega)]
    change proposalSize b + (j.val - proposalSize b) = j.val
    omega
  have hb : 1 + b ≤ coreSize b width := by simp only [coreSize, phaseRunQubits]; omega
  exact swapWirePerm_outside _ _ _ _ (by omega) (by omega)

/-- The retained control followed by the zero-controlled Fourier-test actor word. -/
def trialReadoutWord {b : ℕ} (D : G.GroupAction b) (bit : Bool) (actor : D.Group) :
    QWord (1 + trialTestQubits b) :=
  (splitWord 1 (trialTestQubits b)).symm
    ((fun _ => bit), Lib.GSetupAlt.testWord D.orderUpper.le false actor)

private theorem trialReadoutWord_control {b : ℕ} (D : G.GroupAction b) (bit : Bool) (actor : D.Group) :
    trialReadoutWord D bit actor (Fin.castAdd (trialTestQubits b) (0 : Fin 1)) = bit :=
  congrFun (congrArg Prod.fst (Equiv.apply_symm_apply
    (splitWord 1 (trialTestQubits b)) ((fun _ => bit), Lib.GSetupAlt.testWord D.orderUpper.le false actor))) 0

private theorem trialReadoutWord_test {b : ℕ} (D : G.GroupAction b) (bit : Bool) (actor : D.Group)
    (i : Fin (trialTestQubits b)) :
    trialReadoutWord D bit actor (Fin.natAdd 1 i) = Lib.GSetupAlt.testWord D.orderUpper.le false actor i :=
  congrFun (congrArg Prod.snd (Equiv.apply_symm_apply
    (splitWord 1 (trialTestQubits b)) ((fun _ => bit), Lib.GSetupAlt.testWord D.orderUpper.le false actor))) i

private noncomputable def localInput {b : ℕ} (D : G.GroupAction b) (bit : Bool) (g : D.Group) (t : QWord D.pointBits) :
    QWord (jointSize b D.pointBits) :=
  (splitEquiv (innerCore b D.pointBits)).symm (trialCoreWord D bit g t, fun _ => false)

private noncomputable def localOutput {b : ℕ} (D : G.GroupAction b) (bit : Bool) (g : D.Group) (t : QWord D.pointBits) :
    QWord (jointSize b D.pointBits) :=
  wordPermutation (localSwap b D.pointBits) (localInput D bit g t)

private theorem localOutput_apply {b : ℕ} (D : G.GroupAction b) (bit : Bool) (g : D.Group)
    (t : QWord D.pointBits) (w : Fin (jointSize b D.pointBits)) :
    localOutput D bit g t w = localInput D bit g t (localSwap b D.pointBits w) := by
  change localInput D bit g t ((localSwap b D.pointBits).symm w) = _
  rw [localSwap, swapWirePerm_symm]

private theorem localInput_core {b : ℕ} (D : G.GroupAction b) (bit : Bool) (g : D.Group)
    (t : QWord D.pointBits) (i : Fin (coreSize b D.pointBits)) :
    localInput D bit g t (innerCore b D.pointBits i) = trialCoreWord D bit g t i :=
  congrFun (congrArg Prod.fst (Equiv.apply_symm_apply (splitEquiv (innerCore b D.pointBits))
    (trialCoreWord D bit g t, fun _ => false))) i

private theorem localInput_test {b : ℕ} (D : G.GroupAction b) (bit : Bool) (g : D.Group)
    (t : QWord D.pointBits) (i : Fin (testsSize b)) :
    localInput D bit g t (innerTests b D.pointBits i) = false := by
  apply splitEquiv_symm_apply_of_not
  rintro ⟨j, hj⟩
  have he := congrArg Fin.val hj
  change j.val = coreSize b D.pointBits + i.val at he
  have hj := j.isLt
  omega

private theorem coreWord_actor {b : ℕ} (D : G.GroupAction b) (bit : Bool) (g : D.Group)
    (t : QWord D.pointBits) (i : Fin b) :
    trialCoreWord D bit g t
      (trialActionWires b D.pointBits (Fin.castAdd D.pointBits (Fin.castAdd D.pointBits i))) =
      groupEncoding D.orderUpper.le g i :=
  congrFun (congrArg Prod.fst (trialPacked_data D bit g (fun _ => false) t)) i

private theorem localOutput_control {b : ℕ} (D : G.GroupAction b) (bit : Bool) (g : D.Group) (t : QWord D.pointBits) :
    localOutput D bit g t (innerCore b D.pointBits (phaseRunWire b D.pointBits)) = bit := by
  let w := innerCore b D.pointBits (phaseRunWire b D.pointBits)
  have hw : w.val = 0 := rfl
  rw [localOutput_apply]
  change localInput D bit g t (localSwap b D.pointBits w) = bit
  rw [show localSwap b D.pointBits w = w from swapWirePerm_outside _ _ _ _ (by omega) (by omega)]
  rw [localInput_core]
  exact trialPacked_control D bit g _ _

private theorem localOutput_test {b : ℕ} (D : G.GroupAction b) (bit : Bool) (g : D.Group)
    (t : QWord D.pointBits) (i : Fin (testsSize b)) :
    localOutput D bit g t (innerTests b D.pointBits i) = Lib.GSetupAlt.testWord D.orderUpper.le false g i := by
  let w := innerTests b D.pointBits i
  have hw : w.val = coreSize b D.pointBits + i.val := rfl
  have hcore : 1 + b ≤ coreSize b D.pointBits := by simp only [coreSize, phaseRunQubits]; omega
  rw [localOutput_apply]
  change localInput D bit g t (localSwap b D.pointBits w) = _
  by_cases hi : 1 ≤ i.val ∧ i.val < 1 + b
  · let j : Fin b := ⟨i.val - 1, by omega⟩
    let actor := trialActionWires b D.pointBits (Fin.castAdd D.pointBits (Fin.castAdd D.pointBits j))
    have hwire : localSwap b D.pointBits w = innerCore b D.pointBits actor := by
      apply Fin.ext
      rw [show (localSwap b D.pointBits w).val = 1 + (w.val - (coreSize b D.pointBits + 1))
            from swapWirePerm_second _ _ _ _ (by omega), hw]
      change 1 + (coreSize b D.pointBits + i.val - (coreSize b D.pointBits + 1)) = 1 + (i.val - 1)
      omega
    rw [hwire, localInput_core, coreWord_actor]
    have he : i = ⟨1 + j.val, Lib.GSetupAlt.actorWire_lt j⟩ := by
      apply Fin.ext
      change i.val = 1 + (i.val - 1)
      omega
    rw [he, Lib.GSetupAlt.testWord_actor]
  · have hs : localSwap b D.pointBits w = w := swapWirePerm_outside _ _ _ _ (by omega) (by omega)
    rw [hs, localInput_test]
    by_cases hzero : i.val = 0
    · simp [Lib.GSetupAlt.testWord, hzero]
    · have hwork : ¬i.val - 1 < b := by omega
      simp [Lib.GSetupAlt.testWord, hzero, hwork]

private theorem localOutput_readout {b : ℕ} (D : G.GroupAction b) (bit : Bool) (g : D.Group)
    (t : QWord D.pointBits) :
    localOutput D bit g t ∘ innerReadout b D.pointBits = trialReadoutWord D bit g := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hj : j = 0 := Fin.eq_zero j
    subst j
    simp only [Function.comp_apply, innerReadout, Fin.Embedding.coe_append, Fin.append_left]
    rw [trialReadoutWord_control]
    exact localOutput_control D bit g t
  · simp only [Function.comp_apply, innerReadout, Fin.Embedding.coe_append, Fin.append_right]
    rw [trialReadoutWord_test]
    exact localOutput_test D bit g t j

private theorem coreWord_off_actor {b : ℕ} (D : G.GroupAction b) (bit bit' : Bool) (g g' : D.Group)
    (t : QWord D.pointBits) (j : Fin (coreSize b D.pointBits)) (hj : 1 + b ≤ j.val) :
    trialCoreWord D bit g t j = trialCoreWord D bit' g' t j := by
  by_cases hp : j.val < 1 + (b + D.pointBits)
  · let i : Fin D.pointBits := ⟨j.val - (1 + b), by omega⟩
    have he : j = pointWires b D.pointBits i := by
      apply Fin.ext
      change j.val = 1 + (b + (j.val - (1 + b)))
      omega
    rw [he]
    exact (congrFun (congrArg (fun x => x.2.1) (trialPacked_data D bit g (fun _ => false) t)) i).trans
      (congrFun (congrArg (fun x => x.2.1) (trialPacked_data D bit' g' (fun _ => false) t)) i).symm
  · have hjlt := j.isLt
    change j.val < 1 + (b + D.pointBits + D.pointBits) at hjlt
    let i : Fin D.pointBits := ⟨j.val - (1 + (b + D.pointBits)), by omega⟩
    have he : j = trialTargetWires b D.pointBits i := by
      apply Fin.ext
      change j.val = 1 + (b + D.pointBits + (j.val - (1 + (b + D.pointBits))))
      omega
    rw [he]
    exact (congrFun (congrArg (fun x => x.2.2) (trialPacked_data D bit g (fun _ => false) t)) i).trans
      (congrFun (congrArg (fun x => x.2.2) (trialPacked_data D bit' g' (fun _ => false) t)) i).symm

private theorem localOutput_rest {b : ℕ} (D : G.GroupAction b) (bit bit' : Bool) (g g' : D.Group)
    (t : QWord D.pointBits) :
    (splitEquiv (innerReadout b D.pointBits) (localOutput D bit g t)).2 =
      (splitEquiv (innerReadout b D.pointBits) (localOutput D bit' g' t)).2 := by
  funext k
  let w := k.val
  have hzero : w.val ≠ 0 := by
    intro h
    apply k.property
    refine ⟨Fin.castAdd (testsSize b) (0 : Fin 1), ?_⟩
    apply Fin.ext
    simp only [innerReadout, Fin.Embedding.coe_append, Fin.append_left]
    exact h.symm
  have hcore : w.val < coreSize b D.pointBits := by
    by_contra h
    have hk := w.isLt
    change w.val < coreSize b D.pointBits + testsSize b at hk
    let i : Fin (testsSize b) := ⟨w.val - coreSize b D.pointBits, by omega⟩
    apply k.property
    refine ⟨Fin.natAdd 1 i, ?_⟩
    apply Fin.ext
    simp only [innerReadout, Fin.Embedding.coe_append, Fin.append_right]
    change coreSize b D.pointBits + (w.val - coreSize b D.pointBits) = w.val
    omega
  change localOutput D bit g t w = localOutput D bit' g' t w
  rw [localOutput_apply, localOutput_apply]
  by_cases ha : w.val < 1 + b
  · have hδ : 1 ≤ w.val ∧ w.val < 1 + b := ⟨by omega, ha⟩
    let i : Fin (testsSize b) := ⟨w.val, by
      have ht : 1 + b ≤ testsSize b := by simp only [testsSize, trialTestQubits]; omega
      omega⟩
    have hwire : localSwap b D.pointBits w = innerTests b D.pointBits i := by
      apply Fin.ext
      rw [show (localSwap b D.pointBits w).val = coreSize b D.pointBits + 1 + (w.val - 1)
           from swapWirePerm_first _ _ _ _ hδ]
      change coreSize b D.pointBits + 1 + (w.val - 1) = coreSize b D.pointBits + w.val
      omega
    rw [hwire, localInput_test, localInput_test]
  · have hs : localSwap b D.pointBits w = w := swapWirePerm_outside _ _ _ _ (by omega) (by omega)
    let i : Fin (coreSize b D.pointBits) := ⟨w.val, hcore⟩
    have hi : w = innerCore b D.pointBits i := Fin.ext rfl
    rw [hs, hi, localInput_core, localInput_core]
    exact coreWord_off_actor D bit bit' g g' t i (by exact Nat.le_of_not_gt ha)

theorem trialReadoutWord_ne {b : ℕ} (D : G.GroupAction b) (g g' : D.Group) :
    trialReadoutWord D false g ≠ trialReadoutWord D true g' := by
  intro h
  have he := congrFun h (Fin.castAdd (trialTestQubits b) (0 : Fin 1))
  rw [trialReadoutWord_control, trialReadoutWord_control] at he
  cases he

/-- The retained qubit and the test register immediately before the Fourier tests. -/
noncomputable def trialReadoutState {b : ℕ} (D : G.GroupAction b) (reference shift : D.Group) :
    Density (QWord (1 + trialTestQubits b)) :=
  pairDensity (trialReadoutWord D false reference) (trialReadoutWord D true (reference - shift))
    (trialReadoutWord_ne D reference (reference - shift))

theorem trialReadoutState_entries {b : ℕ} (D : G.GroupAction b) (reference shift : D.Group)
    (x y : QWord (1 + trialTestQubits b)) :
    (trialReadoutState D reference shift).val x y =
      if (x = trialReadoutWord D false reference ∨ x = trialReadoutWord D true (reference - shift)) ∧
        (y = trialReadoutWord D false reference ∨ y = trialReadoutWord D true (reference - shift))
      then 1 / 2 else 0 :=
  pairDensity_entry _ _ _ x y

private theorem readoutPair_factor {b : ℕ} (D : G.GroupAction b) (reference shift : D.Group)
    (t : QWord D.pointBits)
    (distinct : localOutput D false reference t ≠ localOutput D true (reference - shift) t) :
    let wires := innerReadout b D.pointBits
    let rest := (splitEquiv wires (localOutput D false reference t)).2
    pairDensity (localOutput D false reference t) (localOutput D true (reference - shift) t) distinct =
      (((trialReadoutState D reference shift).tensor (Density.basis rest)).reindex (splitEquiv wires)) := by
  dsimp only
  let wires := innerReadout b D.pointBits
  let rest := (splitEquiv wires (localOutput D false reference t)).2
  have hleft : (splitEquiv wires).symm (trialReadoutWord D false reference, rest) =
      localOutput D false reference t := by
    apply (splitEquiv wires).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (localOutput_readout D false reference t).symm rfl
  have hright : (splitEquiv wires).symm (trialReadoutWord D true (reference - shift), rest) =
      localOutput D true (reference - shift) t := by
    apply (splitEquiv wires).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (localOutput_readout D true (reference - shift) t).symm
      (localOutput_rest D false true reference (reference - shift) t)
  change _ = (((trialReadoutState D reference shift).tensor (Density.basis rest)).reindex (splitEquiv wires))
  rw [trialReadoutState, pairDensity_tensor_basis]
  apply Subtype.ext
  ext x y
  rw [pairDensity_entry, pairDensity_entry, hleft, hright]

private theorem tensorPlacement_extend_basis_of_eq {k n total : ℕ} (inner : Fin k ↪ Fin n)
    (outer : Fin n ↪ Fin total) (core : Fin k ↪ Fin total) (wires : inner.trans outer = core)
    (localState : Density (QWord k)) (outside : Density (OutsideWires core))
    (word : OutsideWires inner)
    (hs : ((localState.tensor outside).reindex (splitEquiv core)).SupportedOn
      {x | (splitEquiv inner (x ∘ outer)).2 = word}) :
    ∃ rest : Density (OutsideWires outer),
      (localState.tensor outside).reindex (splitEquiv core) =
        (((localState.tensor (Density.basis word)).reindex (splitEquiv inner)).tensor rest).reindex
          (splitEquiv outer) := by
  subst core
  exact tensorPlacement_extend_basis inner outer localState outside word hs

private theorem tensorPlacement_of_eq {k total : ℕ} (wires target : Fin k ↪ Fin total)
    (he : wires = target) (localState : Density (QWord k)) (rest : Density (OutsideWires wires)) :
    ∃ outside : Density (OutsideWires target),
      (localState.tensor rest).reindex (splitEquiv wires) =
        (localState.tensor outside).reindex (splitEquiv target) := by
  subst target
  exact ⟨rest, rfl⟩

/-- The second swap moves the coherent actor pair onto the test register and leaves
the retained qubit and the tests independent of the other wires. -/
theorem trialSwapToReadout_factor {b : ℕ} (D : G.GroupAction b) (reference shift : D.Group)
    (t : QWord D.pointBits)
    (localState : Density (QWord (phaseRunQubits b D.pointBits)))
    (rest : Density (OutsideWires (trialCoreWires b D.pointBits)))
    (entries : ∀ x y, localState.val x y =
      if (x = trialCoreWord D false reference t ∨ x = trialCoreWord D true (reference - shift) t) ∧
        (y = trialCoreWord D false reference t ∨ y = trialCoreWord D true (reference - shift) t)
      then 1 / 2 else 0)
    (fresh : FreshOn (trialTestWires b D.pointBits)
      ((localState.tensor rest).reindex (splitEquiv (trialCoreWires b D.pointBits)))) :
    let wires := trialReadoutWires b D.pointBits
    let ρ := (localState.tensor rest).reindex (splitEquiv (trialCoreWires b D.pointBits))
    let swap := swapRegisters b 1 (phaseRunQubits b D.pointBits + b ^ 2 * actorAttemptQubits b + 1)
    ∃ outside : Density (OutsideWires wires),
      ρ.applyUnitary (reversibleProgramUnitary _ swap) =
        (((trialReadoutState D reference shift).tensor outside).reindex (splitEquiv wires)) := by
  dsimp only
  let width := D.pointBits
  let core := trialCoreWires b width
  let joint := jointWires b width
  let ρ := (localState.tensor rest).reindex (splitEquiv core)
  have hblank : ρ.SupportedOn {x | (splitEquiv (innerCore b width) (x ∘ joint)).2 = fun _ => false} := by
    have htest (x : QWord (rawTrialQubits b width)) (hx : x ∘ trialTestWires b width = fun _ => false) :
        (splitEquiv (innerCore b width) (x ∘ joint)).2 = fun _ => false := by
      funext j
      have hc : coreSize b width ≤ j.val.val := by
        by_contra h
        exact j.property ⟨⟨j.val.val, by omega⟩, Fin.ext rfl⟩
      have hj := j.val.isLt
      change j.val.val < coreSize b width + testsSize b at hj
      let i : Fin (testsSize b) := ⟨j.val.val - coreSize b width, by omega⟩
      have he : j.val = innerTests b width i := Fin.ext (by
        change j.val.val = coreSize b width + (j.val.val - coreSize b width)
        omega)
      change x (joint j.val) = false
      rw [he]
      exact (congrFun (congrArg DFunLike.coe (innerTests_joint b width)) i ▸ congrFun hx i)
    intro x y h
    exact fresh x y (h.imp (fun hx h' => hx (htest x h')) (fun hy h' => hy (htest y h')))
  have hplaced : ∃ outerRest : Density (OutsideWires joint),
      ρ = (((localState.tensor (Density.basis (fun _ => false))).reindex
        (splitEquiv (innerCore b width))).tensor outerRest).reindex (splitEquiv joint) := by
    exact tensorPlacement_extend_basis_of_eq (innerCore b width) joint core (innerCore_joint b width)
      localState rest (fun _ => false) hblank
  obtain ⟨outerRest, hplaced⟩ := hplaced
  have hdistinct : trialCoreWord D false reference t ≠ trialCoreWord D true (reference - shift) t := by
    intro he
    have h : false = true :=
      (trialPacked_control D false reference (fun _ => false) t).symm.trans
        ((congrFun he (phaseRunWire b width)).trans
          (trialPacked_control D true (reference - shift) (fun _ => false) t))
    cases h
  have hpair : localState =
      pairDensity (trialCoreWord D false reference t) (trialCoreWord D true (reference - shift) t) hdistinct := by
    apply Subtype.ext
    ext x y
    rw [entries, pairDensity_entry]
  have hswap :
      ρ.applyUnitary (reversibleProgramUnitary _ (swapRegisters b 1 (testStart b width + 1))) =
        ρ.reindex (wordPermutation (globalSwap b width)).symm :=
    applyUnitary_swapRegisters _ (globalBounds b width).1 (globalBounds b width).2.1
      (Or.inl (globalBounds b width).2.2)
  rw [hswap, hplaced, tensor_placement_reindex joint (globalSwap b width) (localSwap b width)
    (globalSwap_inside b width) (globalSwap_outside b width)]
  rw [hpair, pairDensity_tensor_basis, pairDensity_reindex]
  change ∃ outside, ((pairDensity (localOutput D false reference t) (localOutput D true (reference - shift) t)
    _).tensor outerRest).reindex (splitEquiv joint) = _
  have houtput : localOutput D false reference t ≠ localOutput D true (reference - shift) t := by
    intro he
    exact trialReadoutWord_ne D reference (reference - shift)
      ((localOutput_readout D false reference t).symm.trans
        ((congrArg (· ∘ innerReadout b width) he).trans (localOutput_readout D true (reference - shift) t)))
  have hfactor := readoutPair_factor D reference shift t houtput
  dsimp only at hfactor
  rw [hfactor, tensorPlacement_trans]
  exact tensorPlacement_of_eq _ _ (innerReadout_joint b width) _ _

end LevelledHE.Lib.GCycleAlt

end
