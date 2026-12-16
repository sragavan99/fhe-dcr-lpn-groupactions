module

public import LevelledHE.Lib.GTransition.LatentPhaseTerm
public import LevelledHE.Lib.GTransition.PhaseConditioning
public import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G Cslib.Probability Cslib.Quantum
open P2 (Density QWord PointPair PrimitiveCode groupTurns equatorialDensity)

variable {b n : ℕ} {D : G.GroupAction b} {acc : Fin n}

/-- The unique actor taking the first point of a term to the second. -/
noncomputable def PhaseJob.shift (job : PhaseJob D n acc) : D.Group :=
  ((D.act_bijective job.pair.1).surjective job.pair.2).choose

theorem PhaseJob.hidden (job : PhaseJob D n acc) : HasHiddenShift D job.pair job.shift :=
  ((D.act_bijective job.pair.1).surjective job.pair.2).choose_spec

theorem PhaseJob.shift_eq (job : PhaseJob D n acc) (s : D.Group) (h : HasHiddenShift D job.pair s) :
    job.shift = s :=
  (D.act_bijective job.pair.1).injective (job.hidden.trans h.symm)

/-- The prescribed checked sum for one term. A zero coefficient completes with sum zero. -/
noncomputable def phaseJobSum (J : ℕ) (job : PhaseJob D n acc) : PMF (Option D.Group) :=
  if job.coefficient = 0 then PMF.pure (some 0)
  else runCheckedTerm (checkedLabel b (actorFailureProbability D job.pair))
    J job.coefficient job.slots.length 0

/-- Draw all the checked term sums independently, keeping them in program order. -/
noncomputable def phaseSumsOnJobs (J : ℕ) : List (PhaseJob D n acc) → PMF (List (Option D.Group))
  | [] => PMF.pure []
  | job :: jobs => (phaseJobSum J job).bind fun sum => (phaseSumsOnJobs J jobs).map (List.cons sum)

abbrev PhaseOutput (D : G.GroupAction b) := Option D.Group × Density (QWord 1)
abbrev LatentPhaseOutput (D : G.GroupAction b) := List (Option D.Group) × PhaseOutput D

/-- After a bad term, the exact continuation supplies the observable output.
The remaining latent sums can still be drawn independently. -/
noncomputable def phaseFailedRemainder (J : ℕ) (jobs : List (PhaseJob D n acc))
    (result : PhaseTermResult D n) : PMF (LatentPhaseOutput D) :=
  (phaseSumsOnJobs J jobs).bind fun sums =>
    (runQubitOutput D .exact (phaseFinish J jobs result.2.1) acc result.2.2).map
      (result.1 :: sums, ·)

private theorem phaseFailedRemainder_map_fst (J : ℕ) (jobs : List (PhaseJob D n acc)) (z : PhaseTermResult D n) :
    (phaseFailedRemainder J jobs z).map Prod.fst = (phaseSumsOnJobs J jobs).map (List.cons z.1) := by
  rw [phaseFailedRemainder, PMF.map_bind]
  change (_ : PMF (List (Option D.Group))) = (phaseSumsOnJobs J jobs).bind
    (fun sums => PMF.pure (z.1 :: sums))
  congr 1
  funext sums
  rw [PMF.map_comp]
  exact PMF.map_const _ _

private theorem phaseFailedRemainder_map_snd (J : ℕ) (jobs : List (PhaseJob D n acc)) (z : PhaseTermResult D n) :
    (phaseFailedRemainder J jobs z).map Prod.snd =
      runQubitOutput D .exact (phaseFinish J jobs z.2.1) acc z.2.2 := by
  rw [phaseFailedRemainder, PMF.map_bind]
  simp only [PMF.map_comp]
  change ((phaseSumsOnJobs J jobs).bind fun sums => (_ : PMF (PhaseOutput D)).map id) = _
  rw [PMF.map_id, PMF.bind_const]

/-- Continue from a term, using fresh latent trials only when the checked history
has completed successfully so far. -/
noncomputable def latentPhaseRemainder (J : ℕ) (jobs : List (PhaseJob D n acc))
    (later : D.Group → Density (QWord n) → PMF (LatentPhaseOutput D)) (result : PhaseTermResult D n) :
    PMF (LatentPhaseOutput D) :=
  match result.1, result.2.1 with
  | some sum, some header =>
      (later header result.2.2).map fun (sums, output) => (some sum :: sums, output)
  | _, _ => phaseFailedRemainder J jobs result

/-- Couple the exact Phase output to a list of checked term sums. -/
noncomputable def latentPhaseOnJobs (J : ℕ) :
    List (PhaseJob D n acc) → D.Group → Density (QWord n) → PMF (LatentPhaseOutput D)
  | [], header, ρ => PMF.pure ([], some header, retainQubit acc ρ)
  | job :: jobs, header, ρ =>
      if job.coefficient = 0 then
        (latentPhaseOnJobs J jobs header ρ).map fun (sums, output) => (some 0 :: sums, output)
      else
        (latentPhaseTerm J job.pair job.coefficient job.shift job.slots header 0 ρ).bind
          (latentPhaseRemainder J jobs (latentPhaseOnJobs J jobs))

theorem phaseSumsOnJobs_finite (J : ℕ) (jobs : List (PhaseJob D n acc)) :
    (phaseSumsOnJobs J jobs).support.Finite := by
  induction jobs with
  | nil => simp [phaseSumsOnJobs]
  | cons job jobs ih =>
    simp only [phaseSumsOnJobs, PMF.support_bind, PMF.support_map]
    exact (Set.toFinite (phaseJobSum J job).support).biUnion (fun sum _ => ih.image _)

private theorem phaseFailedRemainder_finite (J : ℕ) (jobs : List (PhaseJob D n acc)) (z : PhaseTermResult D n) :
    (phaseFailedRemainder J jobs z).support.Finite := by
  rw [phaseFailedRemainder, PMF.support_bind]
  refine (phaseSumsOnJobs_finite J jobs).biUnion (fun sums _ => ?_)
  rw [PMF.support_map]
  exact (runQubitOutput_finite_support D _ _ _).image _

theorem latentPhaseOnJobs_finite (J : ℕ) (jobs : List (PhaseJob D n acc))
    (header : D.Group) (ρ : Density (QWord n)) :
    (latentPhaseOnJobs J jobs header ρ).support.Finite := by
  induction jobs generalizing header ρ with
  | nil => simp [latentPhaseOnJobs]
  | cons job jobs ih =>
    rw [latentPhaseOnJobs]
    split
    · rw [PMF.support_map]
      exact (ih header ρ).image _
    · rw [PMF.support_bind]
      refine (latentPhaseTerm_finite J job.pair job.coefficient job.shift job.slots header 0 ρ).biUnion ?_
      intro z _
      cases hhead : z.1 <;> cases hout : z.2.1 <;> simp only [latentPhaseRemainder, hhead, hout]
      · exact phaseFailedRemainder_finite J jobs z
      · exact phaseFailedRemainder_finite J jobs z
      · exact phaseFailedRemainder_finite J jobs z
      · rw [PMF.support_map]
        exact (ih _ _).image _

/-- The phase associated with a fully checked vector of term sums, before conversion
to its canonical real representative. -/
noncomputable def phaseFrequency (jobs : List (PhaseJob D n acc)) (sums : List (Option D.Group)) : D.Group :=
  (jobs.zipWith (fun job sum => (sum.getD 0) * job.shift) sums).sum

def phaseHeaderUpdate (sums : List (Option D.Group)) : D.Group :=
  (sums.map (·.getD 0)).sum

/-- A complete checked path's recorded output is determined by its term sums. -/
noncomputable def PhaseCompleted (jobs : List (PhaseJob D n acc)) (header frequency : D.Group)
    (result : LatentPhaseOutput D) : Prop :=
  (∀ sum ∈ result.1, sum.isSome) →
    result.2 = (some (header + phaseHeaderUpdate result.1),
      equatorialDensity (groupTurns (frequency + phaseFrequency jobs result.1)))

set_option backward.isDefEq.respectTransparency false in
/-- The latent Phase law couples exactly the independent checked sums to the recorded
circuit output. Every complete checked history gives the predicted final qubit. -/
theorem latentPhaseOnJobs_checked (labelLaw : Statements.lem_g_label)
    (J : ℕ) (jobs : List (PhaseJob D n acc))
    (hsep : (jobs.flatMap PhaseJob.slots).Pairwise PhaseSlot.Disjoint)
    (factors : PhaseFactors n) (outside : PhaseOutside n)
    (state : Density (QWord n)) (hstate : PhaseFactorization factors outside state)
    (hclear : PhaseSlotsClear (jobs.flatMap PhaseJob.slots) factors)
    (header frequency : D.Group)
    (hphase : factors acc = equatorialDensity (groupTurns frequency)) :
    let latent := latentPhaseOnJobs J jobs header state
    latent.map Prod.fst = phaseSumsOnJobs J jobs ∧
      PrimitiveCode.recordedState (runQubitOutput D .exact (phaseOnJobs J jobs header) acc state) =
        PrimitiveCode.recordedState (latent.map Prod.snd) ∧
      ∀ result ∈ latent.support, PhaseCompleted jobs header frequency result := by
  induction jobs generalizing state factors header frequency with
  | nil =>
    refine ⟨by simp only [latentPhaseOnJobs, PMF.pure_map, phaseSumsOnJobs],
      by simp only [latentPhaseOnJobs, phaseOnJobs, List.foldr_nil, Pure.pure, runQubitOutput,
        G.Program.runJoint, G.Program.runJointFrom, PMF.pure_map, Option.isSome_some, ite_true], ?_⟩
    intro result hr _
    rw [latentPhaseOnJobs, PMF.mem_support_pure_iff] at hr
    subst result
    change (some header, retainQubit acc state) =
      (some (header + 0), equatorialDensity (groupTurns (frequency + 0)))
    rw [add_zero, add_zero, HasQubitFactors.retainQubit factors outside state hstate acc, hphase]
  | cons job jobs ih =>
    let reserve := jobs.flatMap PhaseJob.slots
    have hsep' : (job.slots ++ reserve).Pairwise PhaseSlot.Disjoint := hsep
    have htail : reserve.Pairwise PhaseSlot.Disjoint := (List.pairwise_append.mp hsep').2.1
    by_cases hzero : job.coefficient = 0
    · have hc : PhaseSlotsClear reserve factors := fun s hs =>
        hclear s (List.mem_append_right _ hs)
      obtain ⟨hs, hrecorded, hcompleted⟩ := ih htail factors state hstate hc header frequency hphase
      simp only [latentPhaseOnJobs, hzero, ite_true, PMF.map_comp, phaseSumsOnJobs, phaseJobSum,
        PMF.pure_bind]
      constructor
      · rw [← hs, PMF.map_comp]
        rfl
      constructor
      · simp only [phaseOnJobs, List.foldr_cons, hzero, ite_true]
        exact hrecorded
      · intro result hr hgood
        obtain ⟨⟨sums, out⟩, hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
        have htailgood : ∀ sum ∈ sums, sum.isSome := fun s h => hgood s (List.mem_cons_of_mem _ h)
        have hres := hcompleted (sums, out) hr' htailgood
        change out = _ at hres
        change out = _
        rw [hres]
        simp only [phaseHeaderUpdate, List.map_cons, Option.getD_some, List.sum_cons, zero_add,
          phaseFrequency, List.zipWith_cons_cons, zero_mul]
    · let p := latentPhaseTerm J job.pair job.coefficient job.shift job.slots header 0 state
      let K := latentPhaseRemainder J jobs (latentPhaseOnJobs J jobs)
      obtain ⟨htag, hsuccessful⟩ := latentPhaseTerm_checked J job.pair job.coefficient job.shift
        job.slots reserve hsep' factors outside state hstate hclear header 0 frequency hphase
      have hterm := latentPhaseTerm_recorded labelLaw J job.pair job.coefficient job.shift job.hidden
        job.slots jobs hsep' factors outside state hstate hclear header 0 frequency hphase
      have hkernel (z : PhaseTermResult D n) (hz : z ∈ p.support) :
          (K z).map Prod.fst = (phaseSumsOnJobs J jobs).map (List.cons z.1) ∧
          PrimitiveCode.recordedState (runQubitOutput D .exact (phaseFinish J jobs z.2.1) acc z.2.2) =
            PrimitiveCode.recordedState ((K z).map Prod.snd) ∧
          ∀ result ∈ (K z).support, PhaseCompleted (job :: jobs) header frequency result := by
        cases hsum : z.1 with
        | none =>
          have hk : K z = phaseFailedRemainder J jobs z := by
            cases h : z.2.1 <;> simp only [K, latentPhaseRemainder, hsum, h]
          refine ⟨by rw [hk, phaseFailedRemainder_map_fst, hsum], by rw [hk, phaseFailedRemainder_map_snd], ?_⟩
          intro result hr hg
          rw [hk, phaseFailedRemainder, PMF.mem_support_bind_iff] at hr
          obtain ⟨sums, _, hs⟩ := hr
          obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
          have hfalse := hg _ (List.mem_cons_self ..)
          rw [hsum] at hfalse
          contradiction
        | some sum =>
          obtain ⟨hheader, f, hf, hc, hp⟩ := hsuccessful z hz sum hsum
          simp only [sub_zero] at hheader hp
          obtain ⟨hmap, hrecorded, hcompleted⟩ := ih htail f z.2.2 hf hc (header + sum)
            (frequency + sum * job.shift) hp
          simp only [K, latentPhaseRemainder, hsum, hheader, PMF.map_comp]
          constructor
          · rw [← hmap, PMF.map_comp]
            rfl
          constructor
          · exact hrecorded
          · intro result hr hg
            obtain ⟨⟨sums, out⟩, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
            have hu : ∀ s ∈ sums, s.isSome := fun s hs => hg s (List.mem_cons_of_mem _ hs)
            have hout := hcompleted (sums, out) hp hu
            change out = _ at hout
            change out = _
            rw [hout]
            simp only [phaseHeaderUpdate, phaseFrequency, List.map_cons, List.zipWith_cons_cons, Option.getD_some,
              List.sum_cons, add_assoc]
      simp only [latentPhaseOnJobs, hzero, ite_false]
      constructor
      · change (p.bind K).map Prod.fst = (phaseJobSum J job).bind _
        rw [phaseJobSum, ite_eq_right hzero, ← htag, PMF.bind_map, PMF.map_bind]
        exact PMF.bind_congr_on_support _ _ _ (fun z hz => (hkernel z hz).1)
      constructor
      · change PrimitiveCode.recordedState (runQubitOutput D .exact (phaseOnJobs J (job :: jobs) header) acc state) =
          PrimitiveCode.recordedState ((p.bind K).map Prod.snd)
        have hp : phaseOnJobs J (job :: jobs) header =
            (phaseTermOnSlots J job.pair job.coefficient job.slots header 0).bind (phaseFinish J jobs) := by
          simp only [phaseOnJobs, List.foldr_cons, hzero, ite_false]
          rfl
        rw [hp, hterm, PMF.map_bind]
        refine recordedState_bind_congr_kernel p _ _ (latentPhaseTerm_finite _ _ _ _ _ _ _ _)
          (fun z _ => runQubitOutput_finite_support D _ _ _) ?_ (fun z hz => (hkernel z hz).2.1)
        intro z _
        rw [PMF.support_map]
        have hk : (K z).support.Finite := by
          cases hs : z.1 <;> cases ho : z.2.1 <;> simp only [K, latentPhaseRemainder, hs, ho]
          · exact phaseFailedRemainder_finite J jobs z
          · exact phaseFailedRemainder_finite J jobs z
          · exact phaseFailedRemainder_finite J jobs z
          · rw [PMF.support_map]
            exact (latentPhaseOnJobs_finite _ _ _ _).image _
        exact hk.image _
      · intro result hr
        change result ∈ (p.bind K).support at hr
        obtain ⟨z, hz, hz'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
        exact (hkernel z hz).2.2 result hz'

end LevelledHE.Lib.GTransition

end
