module

public import LevelledHE.Lib.GTransition.RegisterFactors
public import LevelledHE.Lib.GTransition.TrialSupport
public import LevelledHE.Lib.GCycleAlt.TrialPairs

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2 Cslib.Quantum Matrix
open G.TransitionArithmetic (swapRegisters)
open GCycleAlt (trialCoreWord trialPackedWord)
open Sanity.P2.Quantum (basis_entry)

def proposalWorkWord (b : ℕ) : OutsideWires (proposalWires b) :=
  fun j => decide (j.val.val = b)

private theorem acceptedActorWord_split {b order : ℕ} [NeZero order] (fit : order ≤ 2 ^ b)
    (g : ZMod order) :
    splitEquiv (proposalWires b) (acceptedActorWord fit g) = (groupEncoding fit g, proposalWorkWord b) := by
  apply Prod.ext
  · exact acceptedActorWord_read fit g
  · funext j
    have hj : ¬ j.val.val < b := by
      intro h
      exact j.property ⟨⟨j.val.val, h⟩, Fin.ext rfl⟩
    change (acceptedActorWord fit g) j.val = _
    simp only [acceptedActorWord, Function.Embedding.coeFn_mk, dite_eq_right hj, proposalWorkWord]

set_option backward.isDefEq.respectTransparency false in
/-- In an accepted proposal, the uniform coherent actor is independent of the comparison
flag and workspace. -/
theorem acceptedActor_factor {b order : ℕ} [NeZero order] (fit : order ≤ 2 ^ b)
    (ρ : Density (QWord (actorAttemptQubits b)))
    (flat : ∀ x y, ρ.val x y =
      if x ∈ Set.range (acceptedActorWord fit) ∧ y ∈ Set.range (acceptedActorWord fit)
      then (order : ℂ)⁻¹ else 0) :
    ∃ actor : Density (QWord b),
      ρ = (actor.tensor (Density.basis (proposalWorkWord b))).reindex (splitEquiv (proposalWires b)) ∧
      ∀ x y, actor.val x y =
        if x ∈ Set.range (groupEncoding fit) ∧ y ∈ Set.range (groupEncoding fit) then (order : ℂ)⁻¹ else 0 := by
  classical
  let e := splitEquiv (proposalWires b)
  let work := proposalWorkWord b
  let unpacked := ρ.reindex e.symm
  have hrange (x : QWord b) :
      e.symm (x, work) ∈ Set.range (acceptedActorWord fit) ↔ x ∈ Set.range (groupEncoding fit) := by
    constructor
    · rintro ⟨g, hg⟩
      have h := congrArg e hg
      rw [Equiv.apply_symm_apply, acceptedActorWord_split] at h
      exact ⟨g, congrArg Prod.fst h⟩
    · rintro ⟨g, hg⟩
      refine ⟨g, e.injective ?_⟩
      rw [Equiv.apply_symm_apply, acceptedActorWord_split, hg]
  have hs : unpacked.SupportedOn {x | x.2 = work} := by
    intro x y h
    change ρ.val (e.symm x) (e.symm y) = 0
    rw [flat, ite_eq_right]
    rintro ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
    have he (q : QWord b × OutsideWires (proposalWires b)) (g : ZMod order)
        (hg : acceptedActorWord fit g = e.symm q) : q.2 = work := by
      have h := congrArg e hg
      rw [Equiv.apply_symm_apply, acceptedActorWord_split] at h
      exact (congrArg Prod.snd h).symm
    exact h.elim (fun hx => hx (he x l hl)) (fun hy => hy (he y r hr))
  have he := tensor_basis_of_support_snd unpacked work hs
  refine ⟨unpacked.discardSecond, ?_, ?_⟩
  · rw [← he]
    dsimp only [unpacked]
    rw [GInfra.density_reindex_trans, Equiv.self_trans_symm, GInfra.density_reindex_refl]
  · intro x y
    have h := congrFun (congrFun (congrArg Subtype.val he) (x, work)) (y, work)
    change ρ.val (e.symm (x, work)) (e.symm (y, work)) =
      unpacked.discardSecond.val x y * (Density.basis work).val work work at h
    rw [basis_entry, ite_eq_left ⟨rfl, rfl⟩, mul_one] at h
    rw [← h, flat]
    simp only [hrange]

abbrev trialCoreActorWires (b width : ℕ) : Fin b ↪ Fin (phaseRunQubits b width) :=
  ((Fin.castAddEmb width).trans (Fin.castAddEmb width)).trans (trialActionWires b width)

theorem trialCoreActorWires_val (b width : ℕ) (i : Fin b) :
    (trialCoreActorWires b width i).val = 1 + i.val :=
  rfl

private theorem trialProposalWires_test_disjoint (b width : ℕ)
    (i : Fin (b ^ 2 * actorAttemptQubits b)) (j : Fin (trialTestQubits b)) :
    trialProposalWires b width i ≠ trialTestWires b width j := by
  intro h
  have he := congrArg Fin.val h
  change phaseRunQubits b width + i.val =
    phaseRunQubits b width + (b ^ 2 * actorAttemptQubits b + j.val) at he
  have hi := i.isLt
  omega

private theorem trialProposalStart_actor_le_end (b width : ℕ) (slot : Fin (b ^ 2)) :
    trialProposalStart b width slot + b ≤ phaseRunQubits b width + b ^ 2 * actorAttemptQubits b := by
  have h : (slot.val + 1) * actorAttemptQubits b ≤ b ^ 2 * actorAttemptQubits b :=
    Nat.mul_le_mul_right (actorAttemptQubits b) slot.isLt
  rw [Nat.add_mul, one_mul] at h
  rw [trialProposalStart_val]
  unfold actorAttemptQubits at h ⊢
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The accepted proposal is a separate coherent actor factor in the full raw-trial register.
The core and test registers are still blank. -/
theorem trialPreparedActor_factor {b : ℕ} (D : G.GroupAction b)
    (result : List Bool × List Bool × Option (Fin (b ^ 2)) × Density (QWord (rawTrialQubits b D.pointBits)))
    (hr : result ∈ (G.Program.runJoint D .exact
      ((prepareActor b D.order D.pointBits).rewire (trialProposalWires b D.pointBits))
      (Density.basis (fun _ => false))).support)
    (slot : Fin (b ^ 2)) (hslot : result.2.2.1 = some slot) :
    let wires := trialActorWires b D.pointBits slot
    ∃ (actor : Density (QWord b)) (rest : Density (OutsideWires wires)),
      result.2.2.2 = (actor.tensor rest).reindex (splitEquiv wires) ∧
      (∀ x y, actor.val x y =
        if x ∈ Set.range (groupEncoding D.orderUpper.le) ∧ y ∈ Set.range (groupEncoding D.orderUpper.le)
        then (D.order : ℂ)⁻¹ else 0) ∧
      FreshOn (trialCoreWires b D.pointBits) result.2.2.2 ∧
      FreshOn (trialTestWires b D.pointBits) result.2.2.2 := by
  classical
  let proposals := trialProposalWires b D.pointBits
  let prepare := prepareActor b D.order D.pointBits
  let core := trialCoreWires b D.pointBits
  let tests := trialTestWires b D.pointBits
  have hfreshCore := FreshOn.rewire_support D.coherentGate .exact prepare proposals core
    (trialProposalWires_disjoint b D.pointBits) (Density.basis (fun _ => false))
    (freshOn_basis_zero _) (freshOn_basis_zero _) [] [] result hr
  have hfreshTest := FreshOn.rewire_support D.coherentGate .exact prepare proposals tests
    (trialProposalWires_test_disjoint b D.pointBits) (Density.basis (fun _ => false))
    (freshOn_basis_zero _) (freshOn_basis_zero _) [] [] result hr
  have hsplit := GInfra.density_basis_split proposals (fun _ => false)
  change result ∈ (G.Program.runJoint D .exact (prepare.rewire proposals)
    (Density.basis (fun _ => false))).support at hr
  rw [← hsplit, GInfra.runJoint_rewire] at hr
  obtain ⟨⟨lhs, rs, s, σ⟩, hlocal, hres⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  have he : s = some slot := (congrArg (fun z => z.2.2.1) hres).trans hslot
  obtain ⟨attempt, others, ha, hentries⟩ := prepareActor_some_factor D.orderUpper.le D.coherentGate .exact
    [] [] (lhs, rs, s, σ) hlocal slot he
  obtain ⟨actor, hactor, hflat⟩ := acceptedActor_factor D.orderUpper.le attempt hentries
  change σ = _ at ha
  have ht := congrArg (fun z => z.2.2.2) hres
  change ((σ.tensor (Density.basis (fun _ => false))).reindex (splitEquiv proposals)) = result.2.2.2 at ht
  rw [ha, hactor, tensorPlacement_trans, tensorPlacement_trans] at ht
  exact ⟨actor, _, ht.symm, hflat, hfreshCore, hfreshTest⟩

private theorem trialCoreWord_splitActor {b : ℕ} (D : G.GroupAction b) (g : D.Group) :
    splitEquiv (trialCoreActorWires b D.pointBits) (trialCoreWord D false g (fun _ => false)) =
      (D.groupEncoding g, fun _ => false) := by
  let word := trialCoreWord D false g (fun _ => false)
  let width := D.pointBits
  have hctrl : word (phaseRunWire b width) = false :=
    congrFun (congrArg Prod.fst ((splitWord 1 (b + width + width)).apply_symm_apply
      ((fun _ => false), (coherentBasisEquiv b width).symm
        (D.groupEncoding g, (fun _ => false), fun _ => false)))) 0
  have haction : coherentBasisEquiv b width (word ∘ trialActionWires b width) =
      (D.groupEncoding g, fun _ => false, fun _ => false) := by
    have h := congrArg (coherentBasisEquiv b width ∘ Prod.snd)
      ((splitWord 1 (b + width + width)).apply_symm_apply
        ((fun _ => false), (coherentBasisEquiv b width).symm
          (D.groupEncoding g, (fun _ => false), fun _ => false)))
    change (coherentBasisEquiv b width) (word ∘ trialActionWires b width) =
      (coherentBasisEquiv b width) ((coherentBasisEquiv b width).symm
        (D.groupEncoding g, (fun _ => false), fun _ => false)) at h
    exact h.trans (Equiv.apply_symm_apply _ _)
  apply Prod.ext
  · change word ∘ trialCoreActorWires b width = D.groupEncoding g
    exact congrArg (fun p : QWord b × QWord width × QWord width => p.1) haction
  · funext j
    change word j.val = false
    by_cases hz : j.val.val = 0
    · have h : j.val = phaseRunWire b width := Fin.ext hz
      rw [h, hctrl]
    · have hout : 1 + b ≤ j.val.val := by
        by_contra! h
        let i : Fin b := ⟨j.val.val - 1, by omega⟩
        apply j.property
        exact ⟨i, Fin.ext (by rw [trialCoreActorWires_val]; dsimp only [i]; omega)⟩
      by_cases hp : j.val.val < 1 + b + width
      · let i : Fin width := ⟨j.val.val - (1 + b), by omega⟩
        have he : pointWires b width i = j.val := Fin.ext (by
          change 1 + (b + i.val) = _
          dsimp only [i]
          omega)
        rw [← he]
        exact congrFun (congrArg (fun p => p.2.1) haction) i
      · have hj := j.val.isLt
        change j.val.val < 1 + (b + width + width) at hj
        let i : Fin width := ⟨j.val.val - (1 + b + width), by omega⟩
        have he : GCycleAlt.trialTargetWires b width i = j.val := Fin.ext (by
          change 1 + (b + width + i.val) = _
          dsimp only [i]
          omega)
        rw [← he]
        exact congrFun (congrArg (fun p => p.2.2) haction) i

private theorem trialCoreWord_mem {b : ℕ} (D : G.GroupAction b) (word : QWord (phaseRunQubits b D.pointBits)) :
    word ∘ trialCoreActorWires b D.pointBits ∈ Set.range D.groupEncoding ∧
      (splitEquiv (trialCoreActorWires b D.pointBits) word).2 = (fun _ => false) ↔
    ∃ g, word = trialCoreWord D false g (fun _ => false) := by
  constructor
  · rintro ⟨⟨g, hg⟩, hblank⟩
    exact ⟨g, (splitEquiv (trialCoreActorWires b D.pointBits)).injective
      ((Prod.ext hg.symm hblank).trans (trialCoreWord_splitActor D g).symm)⟩
  · rintro ⟨g, rfl⟩
    have h := trialCoreWord_splitActor D g
    exact ⟨⟨g, (congrArg Prod.fst h).symm⟩, congrArg Prod.snd h⟩

private theorem trialActor_swap_coreActor {b width : ℕ} (slot : Fin (b ^ 2)) :
    let h := swapActor_bounds b width slot
    let hcore : 1 + b ≤ rawTrialQubits b width := by
      unfold rawTrialQubits phaseRunQubits
      omega
    let p := swapWirePerm h.1 hcore (Or.inr h.2 : trialProposalStart b width slot + b ≤ 1 ∨
      1 + b ≤ trialProposalStart b width slot)
    (trialActorWires b width slot).trans p.toEmbedding =
      (trialCoreActorWires b width).trans (trialCoreWires b width) := by
  dsimp only
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, swapWirePerm_first]
  · change 1 + ((trialActorWires b width slot i).val - trialProposalStart b width slot) = 1 + i.val
    rw [trialActorWires_val, Nat.add_sub_cancel_left]
  · rw [trialActorWires_val]
    have hi := i.isLt
    omega

set_option backward.isDefEq.respectTransparency false in
/-- The first raw-trial swap places the accepted uniform actor into the point-program core,
with its other wires and the translation-test register still blank. -/
theorem trialSwapActor_factor {b : ℕ} (D : G.GroupAction b) (slot : Fin (b ^ 2))
    (before : Density (QWord (rawTrialQubits b D.pointBits)))
    (actor : Density (QWord b)) (outside : Density (OutsideWires (trialActorWires b D.pointBits slot)))
    (hplaced : before = (actor.tensor outside).reindex (splitEquiv (trialActorWires b D.pointBits slot)))
    (hactor : ∀ x y, actor.val x y =
      if x ∈ Set.range D.groupEncoding ∧ y ∈ Set.range D.groupEncoding then (D.order : ℂ)⁻¹ else 0)
    (hcore : FreshOn (trialCoreWires b D.pointBits) before)
    (htest : FreshOn (trialTestWires b D.pointBits) before) :
    let swapped := before.applyUnitary (reversibleProgramUnitary _
      (swapRegisters b (trialProposalStart b D.pointBits slot) 1))
    ∃ (localState : Density (QWord (phaseRunQubits b D.pointBits)))
      (rest : Density (OutsideWires (trialCoreWires b D.pointBits))),
      swapped = (localState.tensor rest).reindex (splitEquiv (trialCoreWires b D.pointBits)) ∧
      (∀ x y, localState.val x y =
        if (∃ g, x = trialCoreWord D false g (fun _ => false)) ∧
          (∃ g, y = trialCoreWord D false g (fun _ => false)) then (D.order : ℂ)⁻¹ else 0) ∧
      FreshOn (trialTestWires b D.pointBits) swapped := by
  classical
  dsimp only
  let width := D.pointBits
  let core := trialCoreWires b width
  let coreActor := trialCoreActorWires b width
  let tests := trialTestWires b width
  let oldActor := trialActorWires b width slot
  let start := trialProposalStart b width slot
  let swapped := before.applyUnitary (reversibleProgramUnitary _ (swapRegisters b start 1))
  have hb := swapActor_bounds b width slot
  have hc : 1 + b ≤ rawTrialQubits b width := by
    unfold rawTrialQubits phaseRunQubits
    omega
  have hsep : start + b ≤ 1 ∨ 1 + b ≤ start := .inr hb.2
  let perm := swapWirePerm hb.1 hc hsep
  have hperm : oldActor.trans perm.toEmbedding = coreActor.trans core := trialActor_swap_coreActor slot
  have hfac : ∃ r : Density (OutsideWires (oldActor.trans perm.toEmbedding)),
      swapped = (actor.tensor r).reindex (splitEquiv (oldActor.trans perm.toEmbedding)) := by
    dsimp only [swapped]
    rw [hplaced, applyUnitary_swapRegisters _ hb.1 hc hsep, reindex_wordPermutation_tensor]
    exact ⟨_, rfl⟩
  rw [hperm] at hfac
  obtain ⟨r, hr⟩ := hfac
  have hblank : swapped.SupportedOn {x | (splitEquiv coreActor (x ∘ core)).2 = fun _ => false} := by
    apply supportedOn_reversible _ _ (swapRegisters_wellFormed hb.1 hc hsep) hcore
    intro x hx
    change x ∘ core = (fun _ => false) at hx
    funext j
    let address := core j.val
    have had : address.val = j.val.val := rfl
    have hstart : phaseRunQubits b width ≤ start := by dsimp only [start]; rw [trialProposalStart_val]; omega
    have hj := j.val.isLt
    have hout : ¬(1 ≤ address.val ∧ address.val < 1 + b) := by
      intro h
      let i : Fin b := ⟨address.val - 1, by omega⟩
      apply j.property
      exact ⟨i, Fin.ext (by rw [trialCoreActorWires_val]; dsimp only [i]; omega)⟩
    change ((swapRegisters b start 1).foldl (fun w g => g.apply w) x) address = false
    rw [swapRegisters_apply x hb.1 hc hsep address, ite_eq_right (by omega), ite_eq_right hout]
    exact congrFun hx j.val
  rw [hr] at hblank
  obtain ⟨afterRest, hafter⟩ := tensorPlacement_extend_basis coreActor core actor r (fun _ => false) hblank
  refine ⟨_, afterRest, hr.trans hafter, ?_, ?_⟩
  · intro x y
    change actor.val (x ∘ coreActor) (y ∘ coreActor) *
      (Density.basis (fun _ : OutsideIndex coreActor => false)).val
        (splitEquiv coreActor x).2 (splitEquiv coreActor y).2 = _
    rw [hactor, basis_entry]
    have hx := trialCoreWord_mem D x
    have hy := trialCoreWord_mem D y
    change (_ ∧ (splitEquiv coreActor x).2 = fun _ => false) ↔ _ at hx
    change (_ ∧ (splitEquiv coreActor y).2 = fun _ => false) ↔ _ at hy
    by_cases hActors : x ∘ coreActor ∈ Set.range D.groupEncoding ∧
        y ∘ coreActor ∈ Set.range D.groupEncoding
    · by_cases hBlank : (splitEquiv coreActor x).2 = (fun _ => false) ∧
          (splitEquiv coreActor y).2 = (fun _ => false)
      · rw [ite_eq_left hActors, ite_eq_left hBlank, ite_eq_left
          ⟨hx.mp ⟨hActors.1, hBlank.1⟩, hy.mp ⟨hActors.2, hBlank.2⟩⟩, mul_one]
      · rw [ite_eq_left hActors, ite_eq_right hBlank, ite_eq_right (fun h =>
          hBlank ⟨(hx.mpr h.1).2, (hy.mpr h.2).2⟩), mul_zero]
    · rw [ite_eq_right hActors, zero_mul, ite_eq_right (fun h =>
        hActors ⟨(hx.mpr h.1).1, (hy.mpr h.2).1⟩)]
  · apply supportedOn_reversible _ _ (swapRegisters_wellFormed hb.1 hc hsep) htest
    intro x hx
    change x ∘ tests = (fun _ => false) at hx
    funext j
    let address := tests j
    have had : address.val = phaseRunQubits b width + (b ^ 2 * actorAttemptQubits b + j.val) := rfl
    have hstart : start + b ≤ phaseRunQubits b width + b ^ 2 * actorAttemptQubits b :=
      trialProposalStart_actor_le_end b width slot
    have hcore : 1 + b ≤ phaseRunQubits b width := by unfold phaseRunQubits; omega
    change ((swapRegisters b start 1).foldl (fun w g => g.apply w) x) address = false
    rw [swapRegisters_apply x hb.1 hc hsep address, ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact congrFun hx j


end LevelledHE.Lib.GTransition

end
