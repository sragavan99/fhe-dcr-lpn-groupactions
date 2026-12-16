module

public import LevelledHE.Lib.GTransition.PhasePlacement
public import LevelledHE.Lib.GLevelled.ProgramFacts

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G Cslib.Quantum
open P2 (PointPair Program QWord Density oneWire fusionStep)
open GRead (program_rewire_bind program_rewire_trans)

variable {b width n : ℕ}

/-- A Phase trial uses its own raw-trial register, which excludes the accumulator. -/
structure PhaseSlot (b width n : ℕ) (accumulator : Fin n) where
  wires : Fin (rawTrialQubits b width) ↪ Fin n
  away : ∀ i, wires i ≠ accumulator

variable {acc : Fin n}

abbrev PhaseSlot.target (slot : PhaseSlot b width n acc) : Fin n :=
  slot.wires (rawTrialWire b width)

abbrev PhaseSlot.Disjoint (a c : PhaseSlot b width n acc) : Prop :=
  ∀ i j, a.wires i ≠ c.wires j

theorem PhaseSlot.Disjoint.symm {a c : PhaseSlot b width n acc} (h : a.Disjoint c) : c.Disjoint a :=
  fun i j he => h j i he.symm

noncomputable abbrev PhaseSlot.retain (slot : PhaseSlot b width n acc) : Fin (1 + outsideWireCount slot.wires) ↪ Fin n :=
  keepWithOutside (oneWire (rawTrialWire b width)) slot.wires

noncomputable def PhaseSlot.localAccumulator (slot : PhaseSlot b width n acc) : Fin (1 + outsideWireCount slot.wires) :=
  liftedAccumulator slot.wires acc slot.away

theorem PhaseSlot.retain_localAccumulator (slot : PhaseSlot b width n acc) :
    slot.retain slot.localAccumulator = acc :=
  liftedAccumulator_keepWithOutside _ _ _ _

theorem PhaseSlot.retain_localTarget (slot : PhaseSlot b width n acc) :
    slot.retain (Fin.castAdd (outsideWireCount slot.wires) (0 : Fin 1)) = slot.target :=
  keepWithOutside_left _ _ _

/-- A disjoint trial can be placed in the part of the register retained after a trial. -/
noncomputable def PhaseSlot.lift (base slot : PhaseSlot b width n acc)
    (separated : base.Disjoint slot) :
    PhaseSlot b width (1 + outsideWireCount base.wires) base.localAccumulator :=
  ⟨outsideEmbedding base.wires slot.wires separated 1, by
    intro i hi
    have h := congrArg base.retain hi
    change (outsideEmbedding base.wires slot.wires separated 1).trans base.retain i =
      base.retain base.localAccumulator at h
    rw [outsideEmbedding_keepWithOutside, base.retain_localAccumulator] at h
    exact slot.away i h⟩

theorem PhaseSlot.lift_wires (base slot : PhaseSlot b width n acc) (separated : base.Disjoint slot) :
    (base.lift slot separated).wires.trans base.retain = slot.wires :=
  outsideEmbedding_keepWithOutside _ _ _ separated

theorem PhaseSlot.lift_target (base slot : PhaseSlot b width n acc) (separated : base.Disjoint slot) :
    base.retain (base.lift slot separated).target = slot.target :=
  DFunLike.congr_fun (base.lift_wires slot separated) _

variable {D : G.GroupAction b} {acc : Fin n}

def PhaseSlot.attempt (pair : PointPair D.Point) (slot : PhaseSlot b D.pointBits n acc) :
    Program b D.pointBits n (Option D.Group) × {wire : Fin n // acc ≠ wire} :=
  ((rawTrialProcedure D pair).program.rewire slot.wires, ⟨slot.target, (slot.away _).symm⟩)

theorem PhaseSlot.attempt_onlyAction (pair : PointPair D.Point) (slot : PhaseSlot b D.pointBits n acc) :
    G.Program.OnlyAction (slot.attempt pair).1 :=
  onlyAction_rewire _ _ (rawTrial_action_calls b D.order D.pointBits (G.encodePointPair D pair)).1

/-- A term is a public pair and coefficient, together with the ordered trial locations. -/
structure PhaseJob (D : G.GroupAction b) (n : ℕ) (acc : Fin n) where
  pair : PointPair D.Point
  coefficient : ℚ
  slots : List (PhaseSlot b D.pointBits n acc)

def phaseTermOnSlots (J : ℕ) (pair : PointPair D.Point) (coefficient : ℚ)
    (slots : List (PhaseSlot b D.pointBits n acc)) (header running : D.Group) :
    Program b D.pointBits n (Option D.Group) :=
  runPhaseTerm J coefficient acc (slots.map (PhaseSlot.attempt pair)) header running

theorem phaseTermOnSlots_cons (J : ℕ) (pair : PointPair D.Point) (coefficient : ℚ)
    (slot : PhaseSlot b D.pointBits n acc) (slots : List (PhaseSlot b D.pointBits n acc))
    (header running : D.Group) :
    phaseTermOnSlots J pair coefficient (slot :: slots) header running =
      (slot.attempt pair).1.bind (phaseAttemptNext J coefficient acc slot.target
        (slot.away _).symm header running (phaseTermOnSlots J pair coefficient slots)) :=
  rfl

theorem phaseTermOnSlots_onlyAction (J : ℕ) (pair : PointPair D.Point) (coefficient : ℚ)
    (slots : List (PhaseSlot b D.pointBits n acc)) (header running : D.Group) :
    G.Program.OnlyAction (phaseTermOnSlots J pair coefficient slots header running) := by
  induction slots generalizing header running with
  | nil => trivial
  | cons slot slots ih =>
    rw [phaseTermOnSlots_cons]
    apply onlyAction_bind _ _ (slot.attempt_onlyAction pair)
    intro estimate
    cases estimate with
    | none => trivial
    | some estimate =>
      simp only [phaseAttemptNext]
      split
      · apply onlyAction_bind _ _ (by exact fun _ => trivial)
        intro sign
        cases sign
        · trivial
        · exact ih _ _
      · exact ih _ _

private theorem phaseAttemptNext_onlyAction (J : ℕ) (coefficient : ℚ) {accumulator target : Fin n}
    (hne : accumulator ≠ target) (header running : D.Group)
    (later : D.Group → D.Group → Program b D.pointBits n (Option D.Group))
    (honly : ∀ h r, G.Program.OnlyAction (later h r)) (estimate : Option D.Group) :
    G.Program.OnlyAction (phaseAttemptNext J coefficient accumulator target hne header running later estimate) := by
  cases estimate with
  | none => trivial
  | some estimate =>
    simp only [phaseAttemptNext]
    split
    · apply onlyAction_bind _ _ (by exact fun _ => trivial)
      intro sign
      cases sign
      · trivial
      · exact honly _ _
    · exact honly _ _

/-- Re-index the remaining attempts of a term through the retained wires of a disjoint trial. -/
noncomputable def PhaseSlot.liftList (base : PhaseSlot b D.pointBits n acc) :
    (slots : List (PhaseSlot b D.pointBits n acc)) → (∀ s ∈ slots, base.Disjoint s) →
    List (PhaseSlot b D.pointBits (1 + outsideWireCount base.wires) base.localAccumulator)
  | [], _ => []
  | slot :: slots, h =>
      base.lift slot (h slot (List.mem_cons_self ..)) ::
        base.liftList slots (fun s hs => h s (List.mem_cons_of_mem _ hs))

/-- The placement of the lifted term is exactly its original program. -/
theorem phaseTermOnSlots_liftList (J : ℕ) (pair : PointPair D.Point) (coefficient : ℚ)
    (base : PhaseSlot b D.pointBits n acc) (slots : List (PhaseSlot b D.pointBits n acc))
    (h : ∀ s ∈ slots, base.Disjoint s) (header running : D.Group) :
    (phaseTermOnSlots J pair coefficient (base.liftList slots h) header running).rewire base.retain =
      phaseTermOnSlots J pair coefficient slots header running := by
  induction slots generalizing header running with
  | nil => rfl
  | cons slot slots ih =>
    rw [PhaseSlot.liftList, phaseTermOnSlots_cons, phaseTermOnSlots_cons, program_rewire_bind]
    have hslots : ∀ h' r, (phaseTermOnSlots J pair coefficient
        (base.liftList slots (fun s hs => h s (List.mem_cons_of_mem _ hs))) h' r).rewire base.retain =
          phaseTermOnSlots J pair coefficient slots h' r :=
      fun h' r => ih _ h' r
    simp only [phaseAttemptNext_rewire, hslots, PhaseSlot.attempt]
    congr 1
    · dsimp only [rawTrialProcedure]
      rw [program_rewire_trans, PhaseSlot.lift_wires]
    funext value
    have hlift (a t : Fin n) (ha : a = acc) (ht : t = slot.target) (hne : a ≠ t) :
        phaseAttemptNext J coefficient a t hne header running
          (phaseTermOnSlots J pair coefficient slots) value =
        phaseAttemptNext J coefficient acc slot.target (slot.away _).symm header running
          (phaseTermOnSlots J pair coefficient slots) value := by
      subst a
      subst t
      rfl
    exact hlift _ _ base.retain_localAccumulator (base.lift_target slot _) _

def phaseOnJobs (J : ℕ) (jobs : List (PhaseJob D n acc)) :
    D.Group → Program b D.pointBits n (Option D.Group) :=
  jobs.foldr (fun (job : PhaseJob D n acc)
      (rest : D.Group → Program b D.pointBits n (Option D.Group)) (header : D.Group) =>
    if job.coefficient = (0 : ℚ) then rest header else
      (phaseTermOnSlots J job.pair job.coefficient job.slots header 0).bind
        (fun value => match value with
          | none => pure none
          | some value => rest value)) (fun value => pure (some value))

theorem phaseOnJobs_onlyAction (J : ℕ) (jobs : List (PhaseJob D n acc)) (header : D.Group) :
    G.Program.OnlyAction (phaseOnJobs J jobs header) := by
  induction jobs generalizing header with
  | nil => trivial
  | cons job jobs ih =>
    unfold phaseOnJobs
    rw [List.foldr_cons]
    split
    · exact ih header
    · apply onlyAction_bind _ _ (phaseTermOnSlots_onlyAction J job.pair _ job.slots _ _)
      intro value
      cases value
      · trivial
      · exact ih _

noncomputable def PhaseJob.liftList (base : PhaseSlot b D.pointBits n acc) :
    (jobs : List (PhaseJob D n acc)) → (∀ job ∈ jobs, ∀ slot ∈ job.slots, base.Disjoint slot) →
    List (PhaseJob D (1 + outsideWireCount base.wires) base.localAccumulator)
  | [], _ => []
  | job :: jobs, h =>
      ⟨job.pair, job.coefficient, base.liftList job.slots (h job (List.mem_cons_self ..))⟩ ::
        PhaseJob.liftList base jobs (fun job hjob => h job (List.mem_cons_of_mem _ hjob))

theorem phaseOnJobs_liftList (J : ℕ) (base : PhaseSlot b D.pointBits n acc)
    (jobs : List (PhaseJob D n acc))
    (h : ∀ job ∈ jobs, ∀ slot ∈ job.slots, base.Disjoint slot) (header : D.Group) :
    (phaseOnJobs J (PhaseJob.liftList base jobs h) header).rewire base.retain = phaseOnJobs J jobs header := by
  induction jobs generalizing header with
  | nil => rfl
  | cons job jobs ih =>
    unfold phaseOnJobs
    rw [PhaseJob.liftList, List.foldr_cons, List.foldr_cons]
    by_cases hc : job.coefficient = 0
    · simp only [hc, ite_true]
      exact ih _ _
    · simp only [hc, ite_false, program_rewire_bind, phaseTermOnSlots_liftList]
      congr 1
      funext value
      cases value with
      | none => rfl
      | some value => exact ih _ _

end LevelledHE.Lib.GTransition

end
