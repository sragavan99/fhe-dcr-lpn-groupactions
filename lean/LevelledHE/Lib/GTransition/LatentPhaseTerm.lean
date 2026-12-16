module

public import LevelledHE.Lib.GTransition.PhaseStep
public import LevelledHE.Lib.GTransition.TrialFourier

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G Cslib.Probability Cslib.Quantum
open P2 (Density QWord OutsideWires PointPair Program PrimitiveCode groupTurns equatorialDensity fusionStep fusionSign)

variable {b n : ℕ} {D : G.GroupAction b} {acc : Fin n}

abbrev PhaseTermResult (D : G.GroupAction b) (n : ℕ) :=
  Option D.Group × (Option D.Group × Density (QWord n))

/-- Execute the controller after installing the state associated with one latent draw. -/
noncomputable def latentPhaseAttempt (J : ℕ) (pair : PointPair D.Point) (coefficient : ℚ)
    (shift : D.Group) (slot : PhaseSlot b D.pointBits n acc)
    (slots : List (PhaseSlot b D.pointBits n acc))
    (later : D.Group → D.Group → Density (QWord n) → PMF (PhaseTermResult D n))
    (header running : D.Group) (state : Density (QWord n)) (event : D.Group × Option D.Group) :
    PMF (PhaseTermResult D n) :=
  let installed := installTrialState slot.wires (rawTrialWire b D.pointBits) state
    (latentTrialOutput shift event).2
  match event.2 with
  | none => PMF.pure (none, none, installed)
  | some estimate =>
      if estimate ≠ event.1 then
        (G.Program.runJoint D .exact (phaseAttemptNext J coefficient acc slot.target (slot.away _).symm
          header running (phaseTermOnSlots J pair coefficient slots) (some estimate)) installed).map
          fun (_, _, result, post) => (none, result, post)
      else if phaseFilter J (running + estimate) coefficient then
        (G.Program.runJoint D .exact (fusionStep acc slot.target (slot.away _).symm) installed).bind
          fun (_, _, sign, post) =>
            let change := fusionSign sign estimate
            if sign then later (header + change) (running + change) post
            else PMF.pure (some (running + change), some (header + change), post)
      else later header running installed

/-- Run a term with the exact controller. During a correct-label history, install the
retained trial state from the latent label. When an estimate is wrong, the exact
continuation still contributes its output, and the checked running sum is absent. -/
noncomputable def latentPhaseTerm (J : ℕ) (pair : PointPair D.Point) (coefficient : ℚ)
    (shift : D.Group) :
    List (PhaseSlot b D.pointBits n acc) → D.Group → D.Group → Density (QWord n) →
      PMF (PhaseTermResult D n)
  | [], _, _, state => PMF.pure (none, none, state)
  | slot :: slots, header, running, state =>
      (latentTrial b (actorFailureProbability D pair)).bind
        (latentPhaseAttempt J pair coefficient shift slot slots (latentPhaseTerm J pair coefficient shift slots)
          header running state)

/-- All wires of a list of future trials are still zero factors. -/
def PhaseSlotsClear {width : ℕ} (slots : List (PhaseSlot b width n acc))
    (factors : Fin n → Density (QWord 1)) : Prop :=
  ∀ slot ∈ slots, ∀ i, factors (slot.wires i) = Density.basis (fun _ => false)

abbrev PhaseFactors (n : ℕ) := Fin n → Density (QWord 1)

abbrev PhaseOutside (n : ℕ) := Density (OutsideWires (Function.Embedding.refl (Fin n)))

abbrev PhaseFactorization (factors : PhaseFactors n) (outside : PhaseOutside n) (ρ : Density (QWord n)) :=
  HasQubitFactors (Function.Embedding.refl (Fin n)) factors outside ρ

private theorem clear_after_install (slot : PhaseSlot b D.pointBits n acc)
    (unused : List (PhaseSlot b D.pointBits n acc))
    (hsep : ∀ s ∈ unused, slot.Disjoint s)
    (factors : PhaseFactors n) (hclear : PhaseSlotsClear unused factors)
    (fresh : Density (QWord 1)) :
    PhaseSlotsClear unused (Function.update factors slot.target fresh) := by
  intro s hs i
  rw [Function.update_of_ne (fun h => hsep s hs (rawTrialWire b D.pointBits) i h.symm)]
  exact hclear s hs i

private theorem clear_after_fusion (slot : PhaseSlot b D.pointBits n acc)
    (unused : List (PhaseSlot b D.pointBits n acc))
    (hsep : ∀ s ∈ unused, slot.Disjoint s)
    (factors : PhaseFactors n) (hclear : PhaseSlotsClear unused factors)
    (control target : Density (QWord 1)) :
    PhaseSlotsClear unused (Function.update (Function.update factors acc control) slot.target target) := by
  apply clear_after_install slot unused hsep
  intro s hs i
  rw [Function.update_of_ne (s.away i)]
  exact hclear s hs i

/-- The ideal trial places its density on the slot's designated trial qubit. -/
private theorem latentPhaseTerm_install (slot : PhaseSlot b D.pointBits n acc)
    (slots : List (PhaseSlot b D.pointBits n acc)) (hsep : ∀ s ∈ slots, slot.Disjoint s)
    (factors : PhaseFactors n) (outside : PhaseOutside n)
    (state : Density (QWord n)) (hstate : PhaseFactorization factors outside state)
    (hclear : PhaseSlotsClear (slot :: slots) factors)
    (frequency label shift : D.Group) (hphase : factors acc = equatorialDensity (groupTurns frequency)) :
    let retained := equatorialDensity (groupTurns (label * shift))
    let installed := installTrialState slot.wires (rawTrialWire b D.pointBits) state retained
    let newFactors := Function.update factors slot.target retained
    PhaseFactorization newFactors outside installed ∧ PhaseSlotsClear slots newFactors ∧
      newFactors acc = equatorialDensity (groupTurns frequency) ∧ newFactors slot.target = retained := by
  dsimp only
  refine ⟨HasQubitFactors.installTrial slot.wires _ factors outside state hstate
      (hclear slot (List.mem_cons_self ..)) _, ?_, ?_, Function.update_self ..⟩
  · exact clear_after_install slot slots hsep factors (fun s hs => hclear s (List.mem_cons_of_mem _ hs)) _
  · rw [Function.update_of_ne (slot.away _).symm, hphase]

/-- A checked successful term contributes its completed sum to the header and the
shift-weighted sum to the accumulator phase. -/
def PhaseTermCompleted (reserve : List (PhaseSlot b D.pointBits n acc)) (outside : PhaseOutside n)
    (shift header running frequency : D.Group) (result : PhaseTermResult D n) : Prop :=
  ∀ sum, result.1 = some sum →
    result.2.1 = some (header + (sum - running)) ∧
    ∃ factors : PhaseFactors n, PhaseFactorization factors outside result.2.2 ∧
      PhaseSlotsClear reserve factors ∧
      factors acc = equatorialDensity (groupTurns (frequency + (sum - running) * shift))

private theorem latentPhaseTerm_fuse (slot : PhaseSlot b D.pointBits n acc)
    (unused : List (PhaseSlot b D.pointBits n acc)) (hsep : ∀ s ∈ unused, slot.Disjoint s)
    (factors : PhaseFactors n) (outside : PhaseOutside n)
    (state : Density (QWord n)) (hstate : PhaseFactorization factors outside state)
    (hclear : PhaseSlotsClear unused factors)
    (frequency label shift : D.Group)
    (hphase : factors acc = equatorialDensity (groupTurns frequency))
    (hinput : factors slot.target = equatorialDensity (groupTurns (label * shift))) :
    ∃ post : Bool → Density (QWord n),
      G.Program.runJoint D .exact (fusionStep acc slot.target (slot.away _).symm) state =
        (PMF.uniformOfFintype Bool).map (fun z => ([z], [z], z, post z)) ∧
      ∀ z, ∃ f : PhaseFactors n, PhaseFactorization f outside (post z) ∧ PhaseSlotsClear unused f ∧
        f acc = equatorialDensity (groupTurns (frequency + fusionSign z label * shift)) := by
  obtain ⟨post, hr, hf⟩ := HasQubitFactors.runFusion D factors outside state hstate
    acc slot.target (slot.away _).symm _ _ hphase hinput [] []
  refine ⟨post, hr, fun z => ?_⟩
  let control := equatorialDensity (groupTurns frequency + fusionSign z (groupTurns (label * shift)))
  let target := Density.basis (fun _ : Fin 1 => z)
  refine ⟨Function.update (Function.update factors acc control) slot.target target, hf z,
    clear_after_fusion slot unused hsep factors hclear control target, ?_⟩
  rw [Function.update_of_ne (slot.away _).symm, Function.update_self]
  exact equatorialDensity_groupTurns_fusion frequency label shift z

set_option backward.isDefEq.respectTransparency false in
/-- The latent circuit's checked sum follows the checked term recurrence. A supported
completion also gives the exact header and a factored phase with every future slot fresh. -/
theorem latentPhaseTerm_checked (J : ℕ) (pair : PointPair D.Point) (coefficient : ℚ)
    (shift : D.Group) (slots reserve : List (PhaseSlot b D.pointBits n acc))
    (hsep : (slots ++ reserve).Pairwise PhaseSlot.Disjoint)
    (factors : PhaseFactors n) (outside : PhaseOutside n)
    (state : Density (QWord n)) (hstate : PhaseFactorization factors outside state)
    (hclear : PhaseSlotsClear (slots ++ reserve) factors)
    (header running frequency : D.Group)
    (hphase : factors acc = equatorialDensity (groupTurns frequency)) :
    let latent := latentPhaseTerm J pair coefficient shift slots header running state
    latent.map Prod.fst =
      runCheckedTerm (checkedLabel (order := D.order) b (actorFailureProbability D pair)) J coefficient slots.length running ∧
      ∀ result ∈ latent.support, PhaseTermCompleted reserve outside shift header running frequency result := by
  induction slots generalizing state factors header running frequency with
  | nil =>
    refine ⟨by simp only [latentPhaseTerm, runCheckedTerm, List.length_nil, PMF.pure_map], fun result hresult sum hsum => ?_⟩
    rw [latentPhaseTerm, PMF.mem_support_pure_iff] at hresult
    rw [hresult] at hsum
    contradiction
  | cons slot slots ih =>
    have hsep' : ∀ s ∈ slots ++ reserve, slot.Disjoint s :=
      (List.pairwise_cons.mp hsep).1
    have htail : (slots ++ reserve).Pairwise PhaseSlot.Disjoint := (List.pairwise_cons.mp hsep).2
    let K := latentPhaseAttempt J pair coefficient shift slot slots
      (latentPhaseTerm J pair coefficient shift slots) header running state
    let checked := runCheckedTerm (checkedLabel (order := D.order) b (actorFailureProbability D pair)) J coefficient slots.length
    let reference (result : D.Group × Bool) : PMF (Option D.Group) :=
      if result.2 then
        if phaseFilter J (running + result.1) coefficient then
          (PMF.uniformOfFintype Bool).bind fun sign =>
            if sign then checked (running - result.1) else PMF.pure (some (running + result.1))
        else checked running
      else PMF.pure none
    have hkernel (event : D.Group × Option D.Group) :
        (K event).map Prod.fst = reference (event.1, event.2 == some event.1) ∧
        ∀ result ∈ (K event).support, PhaseTermCompleted reserve outside shift header running frequency result := by
      obtain ⟨label, estimate⟩ := event
      cases estimate with
      | none =>
        refine ⟨by simp [K, latentPhaseAttempt, reference], fun result hresult sum hsum => ?_⟩
        rw [show K (label, none) = PMF.pure (none, none,
          installTrialState slot.wires (rawTrialWire b D.pointBits) state (Density.basis (fun _ => false))) from rfl,
          PMF.mem_support_pure_iff] at hresult
        rw [hresult] at hsum
        contradiction
      | some estimate =>
        by_cases hequal : estimate = label
        · subst estimate
          simp only [K, latentPhaseAttempt, latentTrialOutput,
            ite_eq_right (fun h : label ≠ label => h rfl), reference, beq_self_eq_true, ite_true]
          obtain ⟨hi, hc, hp, ht⟩ := latentPhaseTerm_install slot (slots ++ reserve) hsep' factors outside state
            hstate hclear frequency label shift hphase
          let f₀ := Function.update factors slot.target (equatorialDensity (groupTurns (label * shift)))
          let σ := installTrialState slot.wires (rawTrialWire b D.pointBits) state
            (equatorialDensity (groupTurns (label * shift)))
          by_cases hfilter : phaseFilter J (running + label) coefficient = true
          · rw [ite_eq_left hfilter, ite_eq_left hfilter]
            obtain ⟨post, hrun, hpost⟩ := latentPhaseTerm_fuse slot (slots ++ reserve) hsep' f₀ outside σ hi hc
              frequency label shift hp ht
            rw [show G.Program.runJoint D .exact (fusionStep acc slot.target (slot.away _).symm)
              (installTrialState slot.wires (rawTrialWire b D.pointBits) state
                (equatorialDensity (groupTurns (label * shift)))) = _ from hrun, PMF.bind_map]
            let branch := fun sign : Bool =>
              if sign then latentPhaseTerm J pair coefficient shift slots
                (header - label) (running - label) (post sign)
              else PMF.pure (some (running + label), some (header + label), post sign)
            obtain ⟨f, hf, hfclear, hfphase⟩ := hpost true
            have hiTrue := ih htail f (post true) hf hfclear (header - label) (running - label)
              (frequency + (-label) * shift) hfphase
            have hb : ∀ z, (branch z).map Prod.fst =
                if z then checked (running - label) else PMF.pure (some (running + label)) := by
              intro z
              cases z
              · exact PMF.pure_map _ _
              · exact hiTrue.1
            have hstep : (fun z : Bool =>
                if z = true then latentPhaseTerm J pair coefficient shift slots
                  (header + fusionSign z label) (running + fusionSign z label) (post z)
                else PMF.pure (some (running + fusionSign z label), some (header + fusionSign z label), post z)) =
                  branch := by
              funext z
              cases z <;> simp [branch, fusionSign, sub_eq_add_neg]
            simp only [Function.comp_def]
            rw [hstep]
            constructor
            · rw [PMF.map_bind]
              simp_rw [hb]
            · intro result hr sum hsum
              obtain ⟨z, _, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
              cases z
              · change result ∈ (PMF.pure (some (running + label), some (header + label), post false)).support at hb
                rw [PMF.mem_support_pure_iff] at hb
                subst result
                have hs : running + label = sum := Option.some.inj hsum
                subst sum
                obtain ⟨f, hf, hc, hp⟩ := hpost false
                refine ⟨by simp, f, hf, fun s hs => hc s (List.mem_append_right _ hs), ?_⟩
                simpa only [fusionSign, Bool.false_eq_true, ite_false, add_sub_cancel_left] using hp
              · change result ∈ (latentPhaseTerm J pair coefficient shift slots
                  (header - label) (running - label) (post true)).support at hb
                obtain ⟨he, f, hf, hc, hp⟩ := hiTrue.2 result hb sum hsum
                refine ⟨?_, f, hf, hc, ?_⟩
                · rw [he]
                  congr 1
                  abel
                · rw [hp]
                  congr 2
                  ring
          · rw [ite_eq_right hfilter, ite_eq_right hfilter]
            exact ih htail f₀ σ hi hc header running frequency hp
        · have hcheck : (some estimate == some label) = false := by
            simp [hequal]
          simp only [K, latentPhaseAttempt, ite_eq_left hequal, reference, hcheck,
            Bool.false_eq_true, ite_false]
          constructor
          · rw [PMF.map_comp]
            exact PMF.map_const _ _
          · intro result hr sum hsum
            obtain ⟨⟨_, _, _, _⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
            contradiction
    constructor
    · change ((latentTrial b (actorFailureProbability D pair)).bind K).map Prod.fst =
        (checkedLabel (order := D.order) b (actorFailureProbability D pair)).bind reference
      rw [PMF.map_bind, ← latentTrial_map_checked, PMF.bind_map]
      congr 1
      funext z
      exact (hkernel z).1
    · intro result hr
      change result ∈ ((latentTrial b (actorFailureProbability D pair)).bind K).support at hr
      obtain ⟨event, _, hresult⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
      exact (hkernel event).2 result hresult

theorem latentPhaseAttempt_finite (J : ℕ) (pair : PointPair D.Point) (coefficient : ℚ)
    (shift : D.Group) (slot : PhaseSlot b D.pointBits n acc) (slots : List (PhaseSlot b D.pointBits n acc))
    (later : D.Group → D.Group → Density (QWord n) → PMF (PhaseTermResult D n))
    (hlater : ∀ h r σ, (later h r σ).support.Finite)
    (header running : D.Group) (state : Density (QWord n)) (event : D.Group × Option D.Group) :
    (latentPhaseAttempt J pair coefficient shift slot slots later header running state event).support.Finite := by
  obtain ⟨label, estimate⟩ := event
  cases estimate with
  | none => simp [latentPhaseAttempt]
  | some estimate =>
    simp only [latentPhaseAttempt]
    split
    · rw [PMF.support_map]
      exact (GLevelled.finite_runJointFrom_support D.coherentGate .exact _ _ [] []).image _
    · split
      · rw [PMF.support_bind]
        refine (GLevelled.finite_runJointFrom_support D.coherentGate .exact _ _ [] []).biUnion ?_
        intro z _
        split
        · apply hlater
        · simp
      · apply hlater

theorem latentPhaseTerm_finite (J : ℕ) (pair : PointPair D.Point) (coefficient : ℚ)
    (shift : D.Group) (slots : List (PhaseSlot b D.pointBits n acc))
    (header running : D.Group) (state : Density (QWord n)) :
    (latentPhaseTerm J pair coefficient shift slots header running state).support.Finite := by
  induction slots generalizing header running state with
  | nil => simp [latentPhaseTerm]
  | cons slot slots ih =>
    simp only [latentPhaseTerm, PMF.support_bind]
    exact (Set.toFinite _).biUnion fun event _ =>
      latentPhaseAttempt_finite J pair coefficient shift slot slots _ ih header running state event

/-- Stop on a term failure or pass the updated header to the remaining terms. -/
def phaseFinish (J : ℕ) (jobs : List (PhaseJob D n acc)) :
    Option D.Group → Program b D.pointBits n (Option D.Group)
  | none => .done none
  | some header => phaseOnJobs J jobs header

theorem phaseFinish_onlyAction (J : ℕ) (jobs : List (PhaseJob D n acc)) (result : Option D.Group) :
    G.Program.OnlyAction (phaseFinish J jobs result) := by
  cases result
  · trivial
  · exact phaseOnJobs_onlyAction _ _ _

theorem phaseFinish_liftList (J : ℕ) (base : PhaseSlot b D.pointBits n acc)
    (jobs : List (PhaseJob D n acc))
    (h : ∀ job ∈ jobs, ∀ slot ∈ job.slots, base.Disjoint slot) (result : Option D.Group) :
    (phaseFinish J (PhaseJob.liftList base jobs h) result).rewire base.retain = phaseFinish J jobs result := by
  cases result
  · rfl
  · exact phaseOnJobs_liftList _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The latent term run has the same recorded output as the exact circuit when
finished with the remaining Phase jobs. -/
theorem latentPhaseTerm_recorded (labelLaw : Statements.lem_g_label)
    (J : ℕ) (pair : PointPair D.Point) (coefficient : ℚ)
    (shift : D.Group) (hidden : HasHiddenShift D pair shift)
    (slots : List (PhaseSlot b D.pointBits n acc)) (jobs : List (PhaseJob D n acc))
    (hsep : (slots ++ jobs.flatMap PhaseJob.slots).Pairwise PhaseSlot.Disjoint)
    (factors : PhaseFactors n) (outside : PhaseOutside n)
    (state : Density (QWord n)) (hstate : PhaseFactorization factors outside state)
    (hclear : PhaseSlotsClear (slots ++ jobs.flatMap PhaseJob.slots) factors)
    (header running frequency : D.Group)
    (hphase : factors acc = equatorialDensity (groupTurns frequency)) :
    PrimitiveCode.recordedState (runQubitOutput D .exact
      ((phaseTermOnSlots J pair coefficient slots header running).bind (phaseFinish J jobs)) acc state) =
      PrimitiveCode.recordedState ((latentPhaseTerm J pair coefficient shift slots header running state).bind
        fun result => runQubitOutput D .exact (phaseFinish J jobs result.2.1) acc result.2.2) := by
  induction slots generalizing state factors header running frequency with
  | nil => simp only [latentPhaseTerm, PMF.pure_bind]; rfl
  | cons slot slots ih =>
    let reserve := jobs.flatMap PhaseJob.slots
    have hsep' : ∀ s ∈ slots ++ reserve, slot.Disjoint s :=
      (List.pairwise_cons.mp hsep).1
    have htail : (slots ++ reserve).Pairwise PhaseSlot.Disjoint := (List.pairwise_cons.mp hsep).2
    have hslots (s) (hs : s ∈ slots) : slot.Disjoint s := hsep' s (List.mem_append_left _ hs)
    have hjobs (job) (hj : job ∈ jobs) (s) (hs : s ∈ job.slots) : slot.Disjoint s :=
      hsep' s (List.mem_append_right _ (List.mem_flatMap.mpr ⟨job, hj, hs⟩))
    let finish := phaseFinish J jobs
    let small := phaseFinish J (PhaseJob.liftList slot jobs hjobs)
    have hsmall : (fun o => (small o).rewire slot.retain) = finish := by
      funext o
      exact phaseFinish_liftList _ _ _ _ _
    have hfresh := HasQubitFactors.freshOn slot.wires factors outside state hstate
      (hclear slot (List.mem_cons_self ..))
    have hstep := phaseTerm_step_recorded labelLaw J pair coefficient shift hidden slot slots hslots
      small rfl (phaseFinish_onlyAction _ _) header running state hfresh
    rw [hsmall] at hstep
    let draw := latentTrial (order := D.order) b (actorFailureProbability D pair)
    let after := phaseAttemptNext J coefficient acc slot.target (slot.away _).symm
      header running (phaseTermOnSlots J pair coefficient slots)
    let K := latentPhaseAttempt J pair coefficient shift slot slots
      (latentPhaseTerm J pair coefficient shift slots) header running state
    let observe := fun result : PhaseTermResult D n => runQubitOutput D .exact (finish result.2.1) acc result.2.2
    rw [hstep, latentPhaseTerm, PMF.bind_bind]
    change PrimitiveCode.recordedState (draw.bind (fun event =>
      runQubitOutput D .exact ((after (latentTrialOutput shift event).1).bind finish) acc
        (installTrialState slot.wires (rawTrialWire b D.pointBits) state (latentTrialOutput shift event).2))) =
      PrimitiveCode.recordedState (draw.bind (fun e => (K e).bind observe))
    refine recordedState_bind_congr_kernel draw _ _ (Set.toFinite _) (fun e _ =>
      runQubitOutput_finite_support D _ _ _) ?_ ?_
    · intro e _
      rw [PMF.support_bind]
      refine (latentPhaseAttempt_finite _ _ _ _ _ _ _
        (latentPhaseTerm_finite J pair coefficient shift slots) _ _ _ e).biUnion ?_
      exact fun r _ => runQubitOutput_finite_support D _ _ _
    · intro e _
      obtain ⟨label, estimate⟩ := e
      cases estimate with
      | none =>
        rw [show K (label, none) = PMF.pure (none, none,
          installTrialState slot.wires (rawTrialWire b D.pointBits) state (Density.basis (fun _ => false))) from rfl,
          PMF.pure_bind]
        rfl
      | some estimate =>
        by_cases he : estimate = label
        · subst estimate
          simp only [K, latentPhaseAttempt, latentTrialOutput,
            ite_eq_right (fun h : label ≠ label => h rfl)]
          obtain ⟨hi, hc, hp, ht⟩ := latentPhaseTerm_install slot (slots ++ reserve) hsep' factors outside state
            hstate hclear frequency label shift hphase
          let f₀ := Function.update factors slot.target (equatorialDensity (groupTurns (label * shift)))
          let σ := installTrialState slot.wires (rawTrialWire b D.pointBits) state
            (equatorialDensity (groupTurns (label * shift)))
          by_cases hfilter : phaseFilter J (running + label) coefficient = true
          · rw [ite_eq_left hfilter]
            let step := fusionStep (κ := b) (width := D.pointBits) acc slot.target (slot.away _).symm
            let cont (z : Bool) : Program b D.pointBits n (Option D.Group) :=
              if z then phaseTermOnSlots J pair coefficient slots (header + fusionSign z label)
                (running + fusionSign z label)
              else .done (some (header + fusionSign z label))
            have hprog : after (some label) = step.bind cont := by
              simp only [after, phaseAttemptNext, hfilter, ite_true]
              rfl
            obtain ⟨post, hrun, hpost⟩ := latentPhaseTerm_fuse slot (slots ++ reserve) hsep' f₀ outside σ hi hc
              frequency label shift hp ht
            change PrimitiveCode.recordedState (runQubitOutput D .exact ((after (some label)).bind finish) acc σ) =
              PrimitiveCode.recordedState (((G.Program.runJoint D .exact step σ).bind _).bind _)
            rw [hprog, show (step.bind cont).bind finish = step.bind (fun z => (cont z).bind finish) from
              bind_assoc (m := Program b D.pointBits n) _ _ _, runQubitOutput_bind,
              show G.Program.runJoint D .exact step σ = _ from hrun, PMF.bind_map, PMF.bind_bind, PMF.bind_map]
            refine recordedState_bind_congr_kernel (PMF.uniformOfFintype Bool) _ _ (Set.toFinite _)
              (fun z _ => runQubitOutput_finite_support D _ _ _) ?_ ?_
            · intro z _
              cases z
              · simp only [Function.comp_def, Bool.false_eq_true, ite_false, PMF.pure_bind]
                exact runQubitOutput_finite_support D _ _ _
              · change ((latentPhaseTerm J pair coefficient shift slots _ _ (post true)).bind observe).support.Finite
                rw [PMF.support_bind]
                exact (latentPhaseTerm_finite _ _ _ _ _ _ _ _).biUnion
                  (fun r _ => runQubitOutput_finite_support D _ _ _)
            · intro sign _
              cases sign
              · change PrimitiveCode.recordedState (runQubitOutput D .exact
                    (finish (some (header + label))) acc (post false)) =
                  PrimitiveCode.recordedState ((PMF.pure (some (running + label), some (header + label), post false)).bind
                    observe)
                rw [PMF.pure_bind]
              · obtain ⟨f, h, hc, hp⟩ := hpost true
                exact ih htail f (post true) h hc (header + fusionSign true label)
                  (running + fusionSign true label) (frequency + fusionSign true label * shift) hp
          · have ha : after (some label) = phaseTermOnSlots J pair coefficient slots header running := by
              simp only [after, phaseAttemptNext, hfilter, Bool.false_eq_true, ite_false]
            rw [ite_eq_right hfilter]
            change PrimitiveCode.recordedState (runQubitOutput D .exact ((after (some label)).bind finish) acc σ) =
              PrimitiveCode.recordedState ((latentPhaseTerm J pair coefficient shift slots header running σ).bind observe)
            rw [ha]
            exact ih htail f₀ σ hi hc header running frequency hp
        · have hk : K (label, some estimate) =
              (G.Program.runJoint D .exact (after (some estimate))
                (installTrialState slot.wires (rawTrialWire b D.pointBits) state
                  (latentTrialOutput shift (label, some estimate)).2)).map
                (fun (_, _, result, post) => (none, result, post)) := by
            simp only [K, latentPhaseAttempt, ite_eq_left he]
            rfl
          rw [hk, PMF.bind_map]
          change PrimitiveCode.recordedState (runQubitOutput D .exact ((after (some estimate)).bind finish) acc _) = _
          rw [runQubitOutput_bind]
          rfl


end LevelledHE.Lib.GTransition

end
