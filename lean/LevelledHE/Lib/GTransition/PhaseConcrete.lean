module

public import LevelledHE.Lib.GTransition.PhaseProductLaw
public import LevelledHE.Lib.GTransition.PhaseSupport

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G Cslib.Probability Cslib.Quantum
open P2 (Density QWord PointPair RawPointPair PrimitiveCode Program PaperGate groupTurns equatorialDensity oneWire)
open scoped BigOperators

def phaseConcreteSlot {b m : ℕ} (D : G.GroupAction b) (J v : ℕ)
    (i : Fin m) (j : Fin (phaseTermCap J v)) :
    PhaseSlot b D.pointBits (phaseQubits b D.pointBits J v m) (phaseAccumulator b D.pointBits J v m) :=
  ⟨phaseWires b D.pointBits J v m i j, (phaseWires_ne_acc b D.pointBits J v m i j · |>.symm)⟩

def phaseConcreteJob {b m : ℕ} (D : G.GroupAction b) (J v : ℕ) (i : Fin m)
    (pair : PointPair D.Point) (coefficient : ℚ) :
    PhaseJob D (phaseQubits b D.pointBits J v m) (phaseAccumulator b D.pointBits J v m) :=
  ⟨pair, coefficient, (List.finRange (phaseTermCap J v)).map (phaseConcreteSlot D J v i)⟩

theorem phaseConcreteJobs_disjoint {b m : ℕ} (D : G.GroupAction b) (J v : ℕ)
    (pairs : Fin m → PointPair D.Point) (coefficients : Fin m → ℚ) :
    ((List.ofFn fun i => phaseConcreteJob D J v i (pairs i) (coefficients i)).flatMap
      PhaseJob.slots).Pairwise PhaseSlot.Disjoint := by
  have hflat :
      (List.ofFn fun i => phaseConcreteJob D J v i (pairs i) (coefficients i)).flatMap PhaseJob.slots =
        (remainingSlots J v (List.finRange m)).map (fun p => phaseConcreteSlot D J v p.1 p.2) := by
    rw [List.ofFn_eq_map, List.flatMap_map, remainingSlots, List.map_flatMap]
    congr 1
    funext i
    simp only [phaseConcreteJob, termSlots, List.map_map]
    rfl
  rw [hflat, List.pairwise_map]
  apply (termSlots_nodup J v _ (List.nodup_finRange _)).imp
  intro i j h
  exact phaseWires_disjoint i j h

set_option backward.isDefEq.respectTransparency false in
private theorem phaseRawTerm_eq_concrete {b : ℕ} (D : G.GroupAction b) (J v : ℕ)
    (raw : List (RawPointPair D.pointBits × ℚ)) (pairs : Fin raw.length → PointPair D.Point)
    (hp : ∀ i, (raw.get i).1 = G.encodePointPair D (pairs i)) (i : Fin raw.length) (header : D.Group) :
    phaseRawTerm D J v raw i header =
      phaseTermOnSlots J (pairs i) (raw.get i).2
        (phaseConcreteJob D J v i (pairs i) (raw.get i).2).slots header 0 := by
  simp only [phaseRawTerm, phaseTermOnSlots, phaseConcreteJob, List.map_map, Function.comp_def,
    phaseConcreteSlot, PhaseSlot.attempt, PhaseSlot.target, rawTrialProcedure]
  rw [hp i]

private theorem phaseRawTerms_eq_concrete {b : ℕ} (D : G.GroupAction b) (J v : ℕ)
    (raw : List (RawPointPair D.pointBits × ℚ)) (pairs : Fin raw.length → PointPair D.Point)
    (hp : ∀ i, (raw.get i).1 = G.encodePointPair D (pairs i))
    (indices : List (Fin raw.length)) (header : D.Group) :
    phaseRawTerms D J v raw indices header =
      phaseOnJobs J (indices.map fun i => phaseConcreteJob D J v i (pairs i) (raw.get i).2) header := by
  induction indices generalizing header with
  | nil => rfl
  | cons i indices ih =>
    simp only [phaseRawTerms, List.foldr_cons, phaseOnJobs, List.map_cons]
    by_cases h : (raw.get i).2 = 0
    · simp only [h, ite_true, phaseConcreteJob]
      exact ih header
    · simp only [phaseConcreteJob, h, ite_false]
      rw [phaseRawTerm_eq_concrete D J v raw pairs hp]
      congr 1
      funext x
      cases x with
      | none => rfl
      | some header => exact ih header

private def termVector {A : Type} (m : ℕ) (fallback : A) (xs : List A) (i : Fin m) : A :=
  xs[i.val]?.getD fallback

private theorem termVector_ofFn {A : Type} {m : ℕ} (fallback : A) (f : Fin m → A) :
    termVector m fallback (List.ofFn f) = f := by
  funext i
  simp [termVector, i.isLt]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Relate the concrete raw Phase program to its latent checked term sums. -/
theorem phaseConcrete_joint (labelLaw : Statements.lem_g_label) {b : ℕ} (D : G.GroupAction b)
    (J v : ℕ) (raw : List (RawPointPair D.pointBits × ℚ)) (pairs : Fin raw.length → PointPair D.Point)
    (hp : ∀ i, (raw.get i).1 = G.encodePointPair D (pairs i)) :
    let acc := phaseAccumulator b D.pointBits J v raw.length
    let law := runQubitOutput D .exact (phaseProgramRaw b D.order D.pointBits J v raw) acc
      (Density.basis (fun _ => false))
    let coefficients := fun i => (raw.get i).2
    ∃ joint : PMF ((Fin raw.length → Option D.Group) × PhaseOutput D),
      joint.map Prod.fst = checkedPhaseSums b J v coefficients (fun i => actorFailureProbability D (pairs i)) ∧
      PrimitiveCode.recordedState law = PrimitiveCode.recordedState (joint.map Prod.snd) ∧
      ∀ z ∈ joint.support, z.1 ∉ checkedPhaseBad →
        z.2 = (some (∑ i, (z.1 i).getD 0),
          equatorialDensity (groupTurns (∑ i, (z.1 i).getD 0 *
            (phaseConcreteJob D J v i (pairs i) (coefficients i)).shift))) := by
  classical
  dsimp only
  let n := phaseQubits b D.pointBits J v raw.length
  let acc := phaseAccumulator b D.pointBits J v raw.length
  let initial : Density (QWord n) := Density.basis (fun _ => false)
  let state := initial.applyUnitary (place (oneWire acc) Gate.hadamard)
  let f : PhaseFactors n := Function.update (fun _ => Density.basis (fun _ => false)) acc (equatorialDensity 0)
  let out : PhaseOutside n := Density.basis (fun _ => false)
  let jobs := fun i => phaseConcreteJob D J v i (pairs i) (raw.get i).2
  let latent := latentPhaseOnJobs J (List.ofFn jobs) 0 state
  have hstate : PhaseFactorization f out state :=
    prepare_accumulator _ _ _ _ (zeroBasis_hasFactors n) acc rfl
  have hclear : PhaseSlotsClear ((List.ofFn jobs).flatMap PhaseJob.slots) f := by
    intro slot hs i
    exact Function.update_of_ne (slot.away i) ..
  have hphase : f acc = equatorialDensity (groupTurns (0 : D.Group)) := by
    simp [f, groupTurns]
  obtain ⟨hsums, hrecorded, hcompleted⟩ :=
    latentPhaseOnJobs_checked labelLaw J (List.ofFn jobs)
      (phaseConcreteJobs_disjoint D J v pairs _) f out state hstate hclear 0 0 hphase
  let forget (z : LatentPhaseOutput D) := (termVector raw.length none z.1, z.2)
  refine ⟨latent.map forget, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    change latent.map (termVector raw.length none ∘ Prod.fst) = _
    rw [← PMF.map_comp, hsums, phaseSumsOnJobs_ofFn, PMF.map_comp, show termVector raw.length none ∘ List.ofFn = id from
      funext (termVector_ofFn none), PMF.map_id]
    unfold checkedPhaseSums
    congr 1
    funext i
    simp only [phaseJobSum, jobs, phaseConcreteJob, List.length_map, List.length_finRange]
  · rw [PMF.map_comp]
    change PrimitiveCode.recordedState (runQubitOutput D .exact
      (phaseProgramRaw b D.order D.pointBits J v raw) acc initial) = PrimitiveCode.recordedState (latent.map Prod.snd)
    rw [← hrecorded, phaseProgramRaw_as_fold, phaseRawTerms_eq_concrete D J v raw pairs hp]
    rw [show (List.finRange raw.length).map jobs = List.ofFn jobs from List.ofFn_eq_map.symm,
      runQubitOutput_bind]
    have hh :
        G.Program.runJoint D .exact (Program.applyGate (.h acc.val) acc.isLt) initial =
          PMF.pure (([] : List Bool), ([] : List Bool), (), state) := by
      simp only [G.Program.runJoint, Program.applyGate, G.Program.runJointFrom]
      rfl
    rw [hh, PMF.pure_bind]
  · intro result hr hgood
    obtain ⟨⟨sums, output⟩, hmem, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    have hls : sums ∈ (latent.map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(sums, output), hmem, rfl⟩
    rw [hsums, phaseSumsOnJobs_ofFn] at hls
    obtain ⟨values, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hls
    have hterms : ∀ sum ∈ List.ofFn values, sum.isSome := by
      intro sum hs
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
      have hnonempty : values k ≠ none := by
        intro he
        apply hgood
        exact ⟨k, by simp only [forget, termVector_ofFn, he]⟩
      cases hv : values k
      · exact (hnonempty hv).elim
      · rfl
    have he := hcompleted (List.ofFn values, output) hmem hterms
    change output = _ at he
    simp only [forget, termVector_ofFn]
    rw [he]
    simp only [phaseHeaderUpdate, phaseFrequency, List.map_ofFn, zipWith_ofFn, List.sum_ofFn, zero_add]
    rfl

private theorem turnPhase_int (z : ℤ) : P2.turnPhase (z : ℝ) = 1 := by
  unfold P2.turnPhase
  rw [show ((↑(2 * Real.pi * (z : ℝ)) : ℂ) * Complex.I) = (z : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast
    ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

private theorem completedPhase_density {order m : ℕ} [NeZero order] (a : ZMod order)
    (bits : Fin m → Bool) (sums : Fin m → Option (ZMod order)) :
    equatorialDensity (groupTurns (∑ i, (sums i).getD 0 * (a + (P2.bitNat (bits i) : ZMod order)))) =
      equatorialDensity (completedPhase a bits sums).2 := by
  apply equatorialDensity_turnPhase_congr
  have hturns : ((groupTurns (∑ i, (sums i).getD 0 * (a + (P2.bitNat (bits i) : ZMod order))) : ℝ) :
      AddCircle (1 : ℝ)) = ((completedPhase a bits sums).2 : ℝ) := by
    let values := fun i => (sums i).getD 0
    let terms := fun i => groupTurns ((P2.bitNat (bits i) : ZMod order) * values i)
    have hsum : ((∑ i, terms i : ℝ) : AddCircle (1 : ℝ)) =
        ∑ i, (terms i : AddCircle (1 : ℝ)) :=
      map_sum (QuotientAddGroup.mk' _) terms Finset.univ
    change (groupTurns (∑ i, values i * (a + (P2.bitNat (bits i) : ZMod order))) : AddCircle (1 : ℝ)) =
        (groupTurns ((∑ i, values i) * a) + ∑ i, terms i : ℝ)
    rw [AddCircle.coe_add, hsum]
    change turnsHom order (∑ i, values i * (a + (P2.bitNat (bits i) : ZMod order))) =
      turnsHom order ((∑ i, values i) * a) + ∑ i, turnsHom order ((P2.bitNat (bits i) : ZMod order) * values i)
    rw [← map_sum, ← map_add]
    congr 1
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  obtain ⟨period, hperiod⟩ := (coe_turn_eq_iff _ _).mp hturns
  rw [hperiod, turnPhase_add, turnPhase_int, mul_one]

/-- Align the raw register layout with the typed term indices and express the completed
accumulator in the actor-plus-bit form of the Phase specification. -/
theorem phaseConcrete_completed_joint (labelLaw : Statements.lem_g_label)
    {b : ℕ} (D : G.GroupAction b) (J v : ℕ) (raw : List (RawPointPair D.pointBits × ℚ))
    {m : ℕ} (hlen : raw.length = m) (a : D.Group)
    (pairs : Fin m → PointPair D.Point) (bits : Fin m → Bool) (coefficients : Fin m → ℚ)
    (hraw : ∀ i, raw.get (Fin.cast hlen.symm i) = (G.encodePointPair D (pairs i), coefficients i))
    (hidden : ∀ i, HasHiddenShift D (pairs i) (a + (P2.bitNat (bits i) : D.Group))) :
    let law := runQubitOutput D .exact (phaseProgramRaw b D.order D.pointBits J v raw)
      (phaseAccumulator b D.pointBits J v raw.length) (Density.basis (fun _ => false))
    let sums := checkedPhaseSums b J v coefficients (fun i => actorFailureProbability D (pairs i))
    ∃ joint : PMF ((Fin m → Option D.Group) × PhaseOutput D),
      joint.map Prod.fst = sums ∧
      PrimitiveCode.recordedState law = PrimitiveCode.recordedState (joint.map Prod.snd) ∧
      ∀ z ∈ joint.support, z.1 ∉ checkedPhaseBad →
        z.2 = (some (completedPhase a bits z.1).1, equatorialDensity (completedPhase a bits z.1).2) := by
  subst m
  have hp (i : Fin raw.length) : (raw.get i).1 = G.encodePointPair D (pairs i) :=
    congrArg Prod.fst (hraw i)
  have hc : (fun i => (raw.get i).2) = coefficients :=
    funext (fun i => congrArg Prod.snd (hraw i))
  obtain ⟨joint, hsums, hrecorded, hgood⟩ := phaseConcrete_joint labelLaw D J v raw pairs hp
  rw [hc] at hsums
  refine ⟨joint, hsums, hrecorded, fun z hz hp => ?_⟩
  rw [hgood z hz hp]
  congr 1
  have hshifts (i : Fin raw.length) :
      (phaseConcreteJob D J v i (pairs i) (raw.get i).2).shift = a + (P2.bitNat (bits i) : D.Group) :=
    PhaseJob.shift_eq _ _ (hidden i)
  simp_rw [hshifts]
  exact completedPhase_density a bits z.1


end LevelledHE.Lib.GTransition

end
