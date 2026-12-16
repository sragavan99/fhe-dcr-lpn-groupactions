module

public import LevelledHE.Lib.GTransition.Actor
public import LevelledHE.Lib.GTransition.Fresh
public import LevelledHE.Defs.G.TransitionLaws
public import LevelledHE.Lib.GLevelled.ProgramFacts

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2 Cslib.Quantum
open scoped ENNReal

private def tryActors (b order width : ℕ) (attempts : List (Fin (b ^ 2))) :
    P2.Program b width (b ^ 2 * actorAttemptQubits b) (Option (Fin (b ^ 2))) :=
  attempts.foldr (fun slot later => do
    let accepted ← (actorAttemptProgram b order width).rewire (blockWires slot)
    if accepted then pure (some slot) else later) (pure none)

private theorem blockWires_disjoint {blocks size : ℕ} {a b : Fin blocks} (h : a ≠ b)
    (i j : Fin size) : blockWires a i ≠ blockWires b j :=
  fun heq => h (congrArg Prod.fst (finProdFinEquiv.injective heq))

private theorem actorRejectProbability {b order : ℕ} (hhalf : 2 ^ (b - 1) ≤ order) (hb : 0 < b) :
    ENNReal.ofReal ((2 ^ b - order : ℕ) * ((2 : ℝ) ^ b)⁻¹) ≤ ENNReal.ofReal (1 / 2) := by
  apply ENNReal.ofReal_le_ofReal
  have hpow : (2 : ℕ) ^ b = 2 * 2 ^ (b - 1) := by
    nth_rw 1 [show b = b - 1 + 1 from (Nat.sub_add_cancel hb).symm]
    exact pow_succ' _ _
  have h2 : (↑((2 : ℕ) ^ b - order) : ℝ) * 2 ≤ (2 : ℝ) ^ b := by
    exact_mod_cast (show ((2 : ℕ) ^ b - order) * 2 ≤ 2 ^ b by omega)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

private theorem tryActors_none {b width : ℕ} (order : ℕ) (horder : order < 2 ^ b)
    (ideal : Gate (b + width + width)) (schedule : G.FixedSchedule b width)
    (attempts : List (Fin (b ^ 2))) (distinct : attempts.Nodup)
    (ρ : Density (QWord (b ^ 2 * actorAttemptQubits b)))
    (hρ : ∀ slot ∈ attempts, FreshOn (blockWires slot) ρ) (history record : List Bool) :
    ((G.Program.runJointFrom ideal schedule (tryActors b order width attempts) ρ history record).map
      (fun x => x.2.2.1)) none =
      ENNReal.ofReal ((2 ^ b - order : ℕ) * ((2 : ℝ) ^ b)⁻¹) ^ attempts.length := by
  classical
  induction attempts generalizing ρ history record with
  | nil =>
    change ((PMF.pure (history, record, (none : Option (Fin (b ^ 2))), ρ)).map
      (fun x => x.2.2.1)) none = _ ^ 0
    rw [PMF.pure_map, pow_zero, PMF.pure_apply_self]
  | cons slot attempts ih =>
    let p := ENNReal.ofReal ((2 ^ b - order : ℕ) * ((2 : ℝ) ^ b)⁻¹)
    let prog := actorAttemptProgram b order width
    let law := G.Program.runJointFrom ideal schedule (prog.rewire (blockWires slot)) ρ history record
    have hf := hρ slot (List.mem_cons_self ..)
    have hp : (law.map fun x => x.2.2.1) false = p := by
      obtain ⟨rest, hr⟩ := hf.split_zero
      dsimp only [law]
      rw [hr, GInfra.runJointFrom_rewire, PMF.map_comp]
      exact actorAttempt_rejectProb order horder ideal schedule history record
    change ((G.Program.runJointFrom ideal schedule
      ((prog.rewire (blockWires slot)).bind (fun accepted =>
        if accepted then .done (some slot) else tryActors b order width attempts))
      ρ history record).map _ ) none = p ^ _
    rw [GInfra.runJointFrom_bind, PMF.map_bind, PMF.bind_apply, List.length_cons, pow_succ' p attempts.length]
    change (∑' x, law x * (((G.Program.runJointFrom ideal schedule
      (if x.2.2.1 then .done (some slot) else tryActors b order width attempts)
      x.2.2.2 x.1 x.2.1).map fun y => y.2.2.1) none)) = p * p ^ attempts.length
    nth_rw 1 [← hp]
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    rintro ⟨h, r, accepted, post⟩
    by_cases hx : (h, r, accepted, post) ∈ law.support
    · cases accepted
      · have fresh (j : Fin (b ^ 2)) (hj : j ∈ attempts) : FreshOn (blockWires j) post := by
          have hne : slot ≠ j := fun heq => (List.nodup_cons.mp distinct).1 (heq ▸ hj)
          exact FreshOn.rewire_support ideal schedule prog (blockWires slot) (blockWires j)
            (blockWires_disjoint hne) ρ hf (hρ j (List.mem_cons_of_mem _ hj)) history record
              (h, r, false, post) hx
        simp only [Bool.false_eq_true, ite_false, ite_true]
        rw [ih (List.nodup_cons.mp distinct).2 post fresh h r]
      · simp [G.Program.runJointFrom, PMF.pure_map, PMF.pure_apply]
    · rw [PMF.mem_support_iff, not_not] at hx
      simp [hx]

/-- The probability that the capped preparation returns no actor is the product
of the rejection probabilities of its distinct fresh proposal registers. -/
theorem prepareActor_none {b width : ℕ} (order : ℕ) (horder : order < 2 ^ b)
    (ideal : Gate (b + width + width)) (schedule : G.FixedSchedule b width)
    (history record : List Bool) :
    ((G.Program.runJointFrom ideal schedule (prepareActor b order width)
        (Density.basis (fun _ => false)) history record).map (fun x => x.2.2.1)) none =
      ENNReal.ofReal ((2 ^ b - order : ℕ) * ((2 : ℝ) ^ b)⁻¹) ^ (b ^ 2) := by
  change ((G.Program.runJointFrom ideal schedule (tryActors b order width (List.finRange (b ^ 2)))
      (Density.basis (fun _ => false)) history record).map (fun x => x.2.2.1)) none = _
  simpa only [List.length_finRange] using
    tryActors_none order horder ideal schedule (List.finRange (b ^ 2)) (List.nodup_finRange _)
      (Density.basis (fun _ => false)) (fun slot _ => freshOn_basis_zero (blockWires slot)) history record

/-- The trial's failure probability is exactly the probability that actor preparation
returns no accepted slot. -/
theorem rawTrial_none_eq_prepareActor {b : ℕ} (D : G.GroupAction b)
    (pair : PointPair D.Point) :
    ((rawTrialOutputLaw D pair).map Prod.fst) none =
      ((G.Program.runJointFrom D.coherentGate .exact (prepareActor b D.order D.pointBits)
        (Density.basis (fun _ => false)) [] []).map (fun x => x.2.2.1)) none := by
  classical
  let core := phaseRunQubits b D.pointBits
  let proposals := b ^ 2 * actorAttemptQubits b
  let tests := trialTestQubits b
  let proposalWires : Fin proposals ↪ Fin (rawTrialQubits b D.pointBits) :=
    (Fin.castAddEmb tests).trans (Fin.natAddEmb core)
  let testWires : Fin tests ↪ Fin (rawTrialQubits b D.pointBits) :=
    (Fin.natAddEmb proposals).trans (Fin.natAddEmb core)
  let p := prepareActor b D.order D.pointBits
  let raw := G.encodePointPair D pair
  let ρ : Density (QWord (rawTrialQubits b D.pointBits)) := Density.basis (fun _ => false)
  let next (accepted : Option (Fin (b ^ 2))) :
      P2.Program b D.pointBits (rawTrialQubits b D.pointBits) (Option D.Group) :=
    match accepted with
    | none => pure none
    | some slot => do
      let start := proposalWires (blockWires slot ⟨0, by unfold actorAttemptQubits; omega⟩)
      G.TransitionArithmetic.applyReversible (G.TransitionArithmetic.swapRegisters b start.val 1)
      (trialPointProgram b D.pointBits raw).rewire (Fin.castAddEmb (proposals + tests))
      G.TransitionArithmetic.applyReversible (G.TransitionArithmetic.swapRegisters b 1 (core + proposals + 1))
      some <$> (trialEstimateProgram b D.order D.pointBits).rewire testWires
  let law := G.Program.runJointFrom D.coherentGate .exact (p.rewire proposalWires) ρ [] []
  unfold rawTrialOutputLaw runQubitOutput
  rw [PMF.map_comp]
  change ((G.Program.runJointFrom D.coherentGate .exact ((p.rewire proposalWires).bind next)
    ρ [] []).map (fun x => x.2.2.1)) none = _
  rw [GInfra.runJointFrom_bind, PMF.map_bind, PMF.bind_apply]
  have hp : law.map (fun x => x.2.2.1) =
      (G.Program.runJointFrom D.coherentGate .exact p (Density.basis (fun _ => false)) [] []).map
        (fun x => x.2.2.1) := by
    have hs := GInfra.density_basis_split proposalWires (fun _ => false)
    change _ = ρ at hs
    dsimp only [law]
    rw [← hs, GInfra.runJointFrom_rewire, PMF.map_comp]
    rfl
  rw [← hp, PMF.map_apply]
  apply tsum_congr
  rintro ⟨h, r, a, post⟩
  cases a with
  | none =>
    change law (h, r, none, post) * (((PMF.pure (h, r, (none : Option D.Group), post)).map
      (fun x => x.2.2.1)) none) = _
    simp only [PMF.pure_map, PMF.pure_apply_self, mul_one, ite_true]
  | some slot =>
    have hnext : (next (some slot)).AllLeaves (fun a => a ≠ none) := by
      simp only [next]
      apply GLevelled.allLeaves_bind (GLevelled.allLeaves_true _) (fun _ _ => ?_)
      apply GLevelled.allLeaves_bind (GLevelled.allLeaves_true _) (fun _ _ => ?_)
      apply GLevelled.allLeaves_bind (GLevelled.allLeaves_true _) (fun _ _ => ?_)
      apply GLevelled.allLeaves_map some
      exact GLevelled.allLeaves_imp (GLevelled.allLeaves_true _) (fun a _ => Option.some_ne_none a)
    let run := G.Program.runJointFrom D.coherentGate .exact (next (some slot)) post h r
    have hzero : (run.map (fun x => x.2.2.1)) none = 0 := by
      by_contra hne
      obtain ⟨x, hx, hxnone⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hne)
      exact (GLevelled.allLeaves_of_mem_runJointFrom D.coherentGate .exact hnext hx) hxnone
    rw [ite_eq_right (show (none : Option (Fin (b ^ 2))) ≠ (h, r, some slot, post).2.2.1 from
      by simp)]
    change law (h, r, some slot, post) * (run.map (fun x => x.2.2.1)) none = 0
    rw [hzero, mul_zero]

/-- The raw trial exhausts only if all proposals reject. Each proposal rejects with
probability at most one half, because the group order has the advertised bit length. -/
theorem rawTrial_actorExhaustion_bound {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point) :
    (((rawTrialOutputLaw D pair).map Prod.fst) none).toReal ≤ actionError b := by
  rw [rawTrial_none_eq_prepareActor, prepareActor_none D.order D.orderUpper]
  have hb : 0 < b := by
    by_contra! h
    have hzero : b = 0 := by omega
    have hp : (2 : ℕ) ^ b = 1 := by simp [hzero]
    exact (not_lt_of_ge D.orderPrime.one_lt.le) (D.orderUpper.trans_eq hp)
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    show actionError b = ((2 : ℝ)⁻¹) ^ (b ^ 2) by rw [actionError, one_div, inv_pow]]
  apply pow_le_pow_left₀ (by positivity)
  have h := actorRejectProbability D.orderLower hb
  simpa only [one_div] using (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h

private theorem tryActors_some_factor {b order width : ℕ} [NeZero order] (horder : order ≤ 2 ^ b)
    (ideal : Gate (b + width + width)) (schedule : G.FixedSchedule b width)
    (attempts : List (Fin (b ^ 2))) (distinct : attempts.Nodup)
    (ρ : Density (QWord (b ^ 2 * actorAttemptQubits b)))
    (hρ : ∀ slot ∈ attempts, FreshOn (blockWires slot) ρ) (history record : List Bool)
    (result : List Bool × List Bool × Option (Fin (b ^ 2)) × Density (QWord (b ^ 2 * actorAttemptQubits b)))
    (hr : result ∈ (G.Program.runJointFrom ideal schedule (tryActors b order width attempts) ρ history record).support)
    (slot : Fin (b ^ 2)) (hs : result.2.2.1 = some slot) :
    ∃ (localState : Density (QWord (actorAttemptQubits b)))
      (outside : Density (OutsideWires (blockWires slot))),
      result.2.2.2 = (localState.tensor outside).reindex (splitEquiv (blockWires slot)) ∧
      ∀ x y, localState.val x y =
        if x ∈ Set.range (acceptedActorWord horder) ∧ y ∈ Set.range (acceptedActorWord horder) then
          (order : ℂ)⁻¹ else 0 := by
  classical
  induction attempts generalizing ρ history record result with
  | nil =>
    have hx : result = (history, record, none, ρ) := (PMF.mem_support_pure_iff _ _).mp hr
    rw [hx] at hs
    cases hs
  | cons head attempts ih =>
    let prog := actorAttemptProgram b order width
    let wires : Fin (actorAttemptQubits b) ↪ Fin (b ^ 2 * actorAttemptQubits b) := blockWires head
    change result ∈ (G.Program.runJointFrom ideal schedule ((prog.rewire wires).bind
      (fun accepted => if accepted then .done (some head) else tryActors b order width attempts))
        ρ history record).support at hr
    rw [GInfra.runJointFrom_bind] at hr
    obtain ⟨⟨h, r, accepted, post⟩, hbranch, htail⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    cases accepted
    · have fresh (j : Fin (b ^ 2)) (hj : j ∈ attempts) : FreshOn (blockWires j) post := by
        have hne : head ≠ j := fun heq => (List.nodup_cons.mp distinct).1 (heq ▸ hj)
        exact FreshOn.rewire_support ideal schedule prog wires (blockWires j)
          (blockWires_disjoint hne) ρ (hρ head (List.mem_cons_self ..))
          (hρ j (List.mem_cons_of_mem _ hj)) history record (h, r, false, post) hbranch
      exact ih (List.nodup_cons.mp distinct).2 post fresh h r result htail hs
    · have hresult : result = (h, r, some head, post) := (PMF.mem_support_pure_iff _ _).mp htail
      subst result
      have hslot : head = slot := Option.some.inj hs
      subst slot
      obtain ⟨rest, hr⟩ := (hρ head (List.mem_cons_self ..)).split_zero
      change (h, r, true, post) ∈ (G.Program.runJointFrom ideal schedule (prog.rewire wires) ρ
        history record).support at hbranch
      rw [hr, GInfra.runJointFrom_rewire] at hbranch
      obtain ⟨⟨lh, lr, bit, localPost⟩, hlocal, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hbranch
      have hb : bit = true := congrArg (fun x => x.2.2.1) heq
      have he : (localPost.tensor rest).reindex (splitEquiv wires) = post := congrArg (fun x => x.2.2.2) heq
      exact ⟨localPost, rest, he.symm,
        actorAttempt_success_entries horder ideal schedule history record (lh, lr, bit, localPost) hlocal hb⟩

/-- The first accepted proposal factors from the other registers and has the same uniform
coherent state as a single accepted proposal. -/
theorem prepareActor_some_factor {b order width : ℕ} [NeZero order] (horder : order ≤ 2 ^ b)
    (ideal : Gate (b + width + width)) (schedule : G.FixedSchedule b width)
    (history record : List Bool)
    (result : List Bool × List Bool × Option (Fin (b ^ 2)) × Density (QWord (b ^ 2 * actorAttemptQubits b)))
    (hr : result ∈ (G.Program.runJointFrom ideal schedule (prepareActor b order width)
      (Density.basis (fun _ => false)) history record).support)
    (slot : Fin (b ^ 2)) (hs : result.2.2.1 = some slot) :
    ∃ (localState : Density (QWord (actorAttemptQubits b)))
      (outside : Density (OutsideWires (blockWires slot))),
      result.2.2.2 = (localState.tensor outside).reindex (splitEquiv (blockWires slot)) ∧
      ∀ x y, localState.val x y =
        if x ∈ Set.range (acceptedActorWord horder) ∧ y ∈ Set.range (acceptedActorWord horder) then
          (order : ℂ)⁻¹ else 0 :=
  tryActors_some_factor horder ideal schedule (List.finRange (b ^ 2)) (List.nodup_finRange _)
    (Density.basis (fun _ => false)) (fun j _ => freshOn_basis_zero (blockWires j)) history record result hr slot hs

/-- If the preparation returns a slot, that proposal's actor register is supported
on the canonical group subspace. -/
theorem prepareActor_some_supported {b order width : ℕ} [NeZero order] (horder : order ≤ 2 ^ b)
    (ideal : Gate (b + width + width)) (schedule : G.FixedSchedule b width)
    (history record : List Bool)
    (result : List Bool × List Bool × Option (Fin (b ^ 2)) × Density (QWord (b ^ 2 * actorAttemptQubits b)))
    (hr : result ∈ (G.Program.runJointFrom ideal schedule (prepareActor b order width)
      (Density.basis (fun _ => false)) history record).support)
    (slot : Fin (b ^ 2)) (hs : result.2.2.1 = some slot) :
    result.2.2.2.SupportedOn {x | x ∘ ((proposalWires b).trans (blockWires slot)) ∈ groupBasis horder} := by
  classical
  obtain ⟨localState, outside, hstate, h⟩ :=
    prepareActor_some_factor horder ideal schedule history record result hr slot hs
  intro x y hxy
  rw [hstate]
  change localState.val (x ∘ blockWires slot) (y ∘ blockWires slot) * _ = _
  rw [h, ite_eq_right, zero_mul]
  intro hmem
  rcases hmem with ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩
  exact hxy.elim
    (fun hx => hx ⟨g, ((congrArg (· ∘ proposalWires b) hg).symm.trans
      (acceptedActorWord_read horder g)).symm⟩)
    (fun hy => hy ⟨g', ((congrArg (· ∘ proposalWires b) hg').symm.trans
      (acceptedActorWord_read horder g')).symm⟩)

end LevelledHE.Lib.GTransition

end
