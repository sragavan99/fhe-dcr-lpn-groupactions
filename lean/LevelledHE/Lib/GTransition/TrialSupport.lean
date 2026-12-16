module

public import LevelledHE.Lib.GTransition.TrialPoint
public import LevelledHE.Lib.GTransition.ActorCap
public import Mathlib.Data.Fin.Tuple.Embedding

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2 Cslib.Quantum
open G.TransitionArithmetic (applyReversible swapRegisters)
open GRead (supportedCalls_of_zero_primitives)

def trialCoreWires (b width : ℕ) :
    Fin (phaseRunQubits b width) ↪ Fin (rawTrialQubits b width) :=
  Fin.castAddEmb (b ^ 2 * actorAttemptQubits b + trialTestQubits b)

def trialProposalWires (b width : ℕ) :
    Fin (b ^ 2 * actorAttemptQubits b) ↪ Fin (rawTrialQubits b width) :=
  (Fin.castAddEmb (trialTestQubits b)).trans (Fin.natAddEmb (phaseRunQubits b width))

/-- The translation-test register, after the core and all actor proposals. -/
def trialTestWires (b width : ℕ) : Fin (trialTestQubits b) ↪ Fin (rawTrialQubits b width) :=
  (Fin.natAddEmb (b ^ 2 * actorAttemptQubits b)).trans (Fin.natAddEmb (phaseRunQubits b width))

/-- The retained qubit followed by the full translation-test register. -/
def trialReadoutWires (b width : ℕ) :
    Fin (1 + trialTestQubits b) ↪ Fin (rawTrialQubits b width) :=
  Fin.Embedding.append (x := oneWire (rawTrialWire b width)) (y := trialTestWires b width)
    (Set.disjoint_range_iff.mpr (by
      intro i j h
      have he := congrArg Fin.val h
      change 0 = phaseRunQubits b width + (b ^ 2 * actorAttemptQubits b + j.val) at he
      have hp := (phaseRunWire b width).isLt
      change 0 < phaseRunQubits b width at hp
      omega))

theorem trialReadoutWires_control (b width : ℕ) :
    trialReadoutWires b width (Fin.castAdd (trialTestQubits b) (0 : Fin 1)) = rawTrialWire b width := by
  simp only [trialReadoutWires, Fin.Embedding.coe_append, Fin.append_left]
  rfl

theorem trialReadoutWires_tests (b width : ℕ) :
    (Fin.natAddEmb 1).trans (trialReadoutWires b width) = trialTestWires b width := by
  apply Function.Embedding.ext
  intro i
  change Fin.append (oneWire (rawTrialWire b width)) (trialTestWires b width) (Fin.natAdd 1 i) = _
  exact Fin.append_right _ _ _

def trialProposalStart (b width : ℕ) (slot : Fin (b ^ 2)) : ℕ :=
  (trialProposalWires b width (blockWires slot ⟨0, by unfold actorAttemptQubits; omega⟩)).val

def trialActorWires (b width : ℕ) (slot : Fin (b ^ 2)) : Fin b ↪ Fin (rawTrialQubits b width) :=
  ((proposalWires b).trans (blockWires slot)).trans (trialProposalWires b width)

theorem trialProposalStart_val (b width : ℕ) (slot : Fin (b ^ 2)) :
    trialProposalStart b width slot = phaseRunQubits b width + (slot.val * actorAttemptQubits b) := by
  change phaseRunQubits b width + (0 + actorAttemptQubits b * slot.val) = _
  rw [Nat.zero_add, Nat.mul_comm]

theorem trialActorWires_val (b width : ℕ) (slot : Fin (b ^ 2)) (i : Fin b) :
    (trialActorWires b width slot i).val = trialProposalStart b width slot + i.val := by
  change phaseRunQubits b width + (i.val + actorAttemptQubits b * slot.val) = _
  rw [trialProposalStart_val]
  ac_rfl

theorem trialProposalWires_disjoint (b width : ℕ)
    (i : Fin (b ^ 2 * actorAttemptQubits b)) (j : Fin (phaseRunQubits b width)) :
    trialProposalWires b width i ≠ trialCoreWires b width j := by
  intro heq
  have h := congrArg Fin.val heq
  change phaseRunQubits b width + i.val = j.val at h
  have hj := j.isLt
  omega

theorem swapActor_bounds (b width : ℕ) (slot : Fin (b ^ 2)) :
    trialProposalStart b width slot + b ≤ rawTrialQubits b width ∧
      1 + b ≤ trialProposalStart b width slot := by
  have hmul : (slot.val + 1) * actorAttemptQubits b ≤ b ^ 2 * actorAttemptQubits b :=
    Nat.mul_le_mul_right _ slot.isLt
  have hstart := trialProposalStart_val b width slot
  rw [Nat.add_mul, one_mul] at hmul
  simp only [rawTrialQubits, phaseRunQubits, actorAttemptQubits] at hmul hstart ⊢
  omega

private theorem swapActor_support {b : ℕ} (D : G.GroupAction b) (slot : Fin (b ^ 2))
    (ρ : Density (QWord (rawTrialQubits b D.pointBits)))
    (hvalid : ρ.SupportedOn {x | x ∘ trialActorWires b D.pointBits slot ∈ groupBasis D.orderUpper.le})
    (hfresh : FreshOn (trialCoreWires b D.pointBits) ρ) :
    (ρ.applyUnitary (reversibleProgramUnitary _ (swapRegisters b (trialProposalStart b D.pointBits slot) 1))).SupportedOn {x | x ∘ trialCoreWires b D.pointBits ∈ TrialPointInput D} := by
  let start := trialProposalStart b D.pointBits slot
  let core := trialCoreWires b D.pointBits
  have hb := swapActor_bounds b D.pointBits slot
  have hcore : 1 + b ≤ rawTrialQubits b D.pointBits := by omega
  have hsep : start + b ≤ 1 ∨ 1 + b ≤ start := Or.inr hb.2
  refine supportedOn_reversible (allowed := {x | x ∘ trialActorWires b D.pointBits slot ∈
    groupBasis D.orderUpper.le ∧ x ∘ core = fun _ => false}) _ _
    (swapRegisters_wellFormed hb.1 hcore hsep) ?_ ?_
  · intro x y hxy
    have hor : (x ∉ {w | w ∘ trialActorWires b D.pointBits slot ∈ groupBasis D.orderUpper.le} ∨
        y ∉ {w | w ∘ trialActorWires b D.pointBits slot ∈ groupBasis D.orderUpper.le}) ∨
        (x ∉ {w | w ∘ core = fun _ => false} ∨ y ∉ {w | w ∘ core = fun _ => false}) := by
      simpa only [Set.mem_ofPred_eq, not_and_or, or_assoc, or_left_comm, or_comm] using hxy
    exact hor.elim (hvalid x y) (hfresh x y)
  · intro x hx
    change (x ∘ trialActorWires b D.pointBits slot ∈ groupBasis D.orderUpper.le) ∧
      x ∘ core = (fun _ => false) at hx
    let out := (swapRegisters b start 1).foldl (fun w g => g.apply w) x
    have hActor : (coherentBasisEquiv b D.pointBits ((out ∘ core) ∘ trialActionWires b D.pointBits)).1 =
        x ∘ trialActorWires b D.pointBits slot := by
      funext i
      let wire := core ((trialActionWires b D.pointBits)
        ((Fin.castAddEmb D.pointBits) ((Fin.castAddEmb D.pointBits) i)))
      change out wire = x (trialActorWires b D.pointBits slot i)
      have hv : wire.val = 1 + i.val := rfl
      have hi := i.isLt
      unfold out
      rw [swapRegisters_apply x hb.1 hcore hsep wire, ite_eq_right (by omega),
        ite_eq_left (by omega), hv, Nat.add_sub_cancel_left, ← trialActorWires_val]
      simp [readWire, (trialActorWires b D.pointBits slot i).isLt]
    have hPoint : (out ∘ core) ∘ pointWires b D.pointBits = fun _ => false := by
      funext i
      let wire := core (pointWires b D.pointBits i)
      change out wire = false
      have hv : wire.val = 1 + (b + i.val) := rfl
      have hc : wire.val < phaseRunQubits b D.pointBits := (pointWires b D.pointBits i).isLt
      have hstart : phaseRunQubits b D.pointBits ≤ start := by dsimp only [start]; rw [trialProposalStart_val]; omega
      unfold out
      rw [swapRegisters_apply x hb.1 hcore hsep wire, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact congrFun hx.2 (pointWires b D.pointBits i)
    exact ⟨hActor.symm ▸ hx.1, hPoint⟩

/-- The raw trial's sole primitive is called on the valid actor and point subspace. -/
theorem rawTrial_supported {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point) :
    (rawTrialProcedure D pair).program.SupportedCalls D.toGroupAction
      (rawTrialProcedure D pair).initialState := by
  classical
  let width := D.pointBits
  let core := trialCoreWires b width
  let proposals := trialProposalWires b width
  let tests : Fin (trialTestQubits b) ↪ Fin (rawTrialQubits b width) :=
    (Fin.natAddEmb (b ^ 2 * actorAttemptQubits b)).trans (Fin.natAddEmb (phaseRunQubits b width))
  let raw := G.encodePointPair D pair
  let prepare := prepareActor b D.order width
  let ρ : Density (QWord (rawTrialQubits b width)) := Density.basis (fun _ => false)
  let next (o : Option (Fin (b ^ 2))) : Program b width (rawTrialQubits b width) (Option D.Group) :=
    match o with
    | none => pure none
    | some slot => do
      applyReversible (swapRegisters b (trialProposalStart b width slot) 1)
      (trialPointProgram b width raw).rewire core
      applyReversible (swapRegisters b 1 (phaseRunQubits b width + b ^ 2 * actorAttemptQubits b + 1))
      some <$> (trialEstimateProgram b D.order width).rewire tests
  change ((prepare.rewire proposals).bind next).SupportedCalls D.toGroupAction ρ
  have hprep : (prepare.rewire proposals).maxOperations true = 0 := by
    rw [maxOperations_rewire, prepareActor_noCalls]
  apply supportedCalls_bind_of_run D _ _ ρ (supportedCalls_of_zero_primitives D hprep ρ) (history := []) (record := [])
  · exact GRead.onlyAction_of_zero_primitives hprep
  · intro result hr
    let post := result.2.2.2
    have hf : FreshOn core post :=
      FreshOn.rewire_support D.coherentGate .exact prepare proposals core
        (trialProposalWires_disjoint b width) ρ (freshOn_basis_zero _) (freshOn_basis_zero _) [] [] result hr
    cases h : result.2.2.1 with
    | none => trivial
    | some slot =>
      let swap := swapRegisters b (trialProposalStart b width slot) 1
      let finish : Program b width (rawTrialQubits b width) (Option D.Group) := do
        applyReversible (swapRegisters b 1 (phaseRunQubits b width + b ^ 2 * actorAttemptQubits b + 1))
        some <$> (trialEstimateProgram b D.order width).rewire tests
      change ((applyReversible swap).bind (fun _ =>
        ((trialPointProgram b width raw).rewire core).bind (fun _ => finish))).SupportedCalls D.toGroupAction post
      have hv : post.SupportedOn {x | x ∘ trialActorWires b width slot ∈ groupBasis D.orderUpper.le} := by
        have hs := GInfra.density_basis_split proposals (fun _ => false)
        change _ = ρ at hs
        rw [← hs, GInfra.runJointFrom_rewire] at hr
        obtain ⟨localResult, hlocal, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
        obtain ⟨lh, lr, o, σ⟩ := localResult
        have ho : o = some slot := (congrArg (fun x => x.2.2.1) heq).trans h
        have hσ := prepareActor_some_supported D.orderUpper.le D.coherentGate .exact [] []
          (lh, lr, o, σ) hlocal slot ho
        intro x y hxy
        have hPost := congrArg (fun x => x.2.2.2) heq
        change _ = post at hPost
        rw [← hPost]
        change σ.val (x ∘ proposals) (y ∘ proposals) * _ = 0
        rw [hσ (x ∘ proposals) (y ∘ proposals) hxy, zero_mul]
      have hswap : (applyReversible (b := b) (width := width) (n := rawTrialQubits b width) swap).maxOperations true = 0 := applyReversible_noCalls swap
      apply supportedCalls_bind_of_run D _ _ post (supportedCalls_of_zero_primitives D hswap post) (history := []) (record := [])
      · exact GRead.onlyAction_of_zero_primitives hswap
      · intro swapped hs
        rw [runJointFrom_applyReversible] at hs
        rw [(PMF.mem_support_pure_iff _ _).mp hs]
        have hCall := trialPoint_supported_place D pair core _ (swapActor_support D slot post hv hf)
        apply GRead.supportedCalls_bind D hCall
        intro _ state
        apply GRead.supportedCalls_bind D (supportedCalls_of_zero_primitives D (applyReversible_noCalls _) state)
        intro _ state'
        change (((trialEstimateProgram b D.order width).rewire tests).bind fun a =>
          .done (some a)).SupportedCalls D.toGroupAction state'
        apply GRead.supportedCalls_bind D (next := fun a => .done (some a)) _ (fun _ _ => trivial)
        apply supportedCalls_of_zero_primitives D _ state'
        rw [maxOperations_rewire]
        exact trialEstimateProgram_noCalls b D.order width

end LevelledHE.Lib.GTransition

end
