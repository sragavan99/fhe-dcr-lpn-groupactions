module

public import LevelledHE.Lib.GTransition.TrialContinuation
public import LevelledHE.Lib.GRead.LanePlacement
public import LevelledHE.Lib.GLevelled.ProgramFacts

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2 Cslib.Quantum Cslib.Probability
open GRead (program_rewire_bind program_rewire_trans)

variable {k n total width b order : ℕ}

/-- A disjoint register can be addressed after retaining just the indicated trial wires
and the full outside register. -/
noncomputable def outsideEmbedding (outer : Fin n ↪ Fin total)
    (wires : Fin k ↪ Fin total) (disjoint : ∀ i j, outer i ≠ wires j) (kept : ℕ) :
    Fin k ↪ Fin (kept + outsideWireCount outer) :=
  ⟨fun j => Fin.natAdd kept ((outsideWireIndex outer).symm
      ⟨wires j, fun ⟨i, hi⟩ => disjoint i j hi⟩), by
    intro i j h
    apply wires.injective
    exact congrArg Subtype.val ((outsideWireIndex outer).symm.injective
      ((Fin.natAddEmb kept).injective h))⟩

theorem outsideEmbedding_keepWithOutside {kept : ℕ} (inner : Fin kept ↪ Fin n)
    (outer : Fin n ↪ Fin total) (wires : Fin k ↪ Fin total)
    (disjoint : ∀ i j, outer i ≠ wires j) :
    (outsideEmbedding outer wires disjoint kept).trans (keepWithOutside inner outer) = wires := by
  apply Function.Embedding.ext
  intro j
  change keepWithOutside inner outer (Fin.natAdd kept
    ((outsideWireIndex outer).symm ⟨wires j, _⟩)) = wires j
  rw [keepWithOutside_right, Equiv.apply_symm_apply]

theorem fusionStep_rewire (wires : Fin n ↪ Fin total)
    (accumulator target : Fin n) (distinct : accumulator ≠ target) :
    (fusionStep (κ := b) (width := width) accumulator target distinct).rewire wires =
      fusionStep (wires accumulator) (wires target) (fun h => distinct (wires.injective h)) :=
  rfl

theorem runPhaseTerm_rewire (wires : Fin n ↪ Fin total) (J : ℕ) (coefficient : ℚ)
    (accumulator : Fin n)
    (attempts : List (Program b width n (Option (ZMod order)) × {i : Fin n // accumulator ≠ i}))
    (header running : ZMod order) :
    (runPhaseTerm J coefficient accumulator attempts header running).rewire wires =
      runPhaseTerm J coefficient (wires accumulator)
        (attempts.map fun (trial, target) =>
          (trial.rewire wires, ⟨wires target.val, fun h => target.property (wires.injective h)⟩))
        header running := by
  induction attempts generalizing header running with
  | nil => rfl
  | cons job jobs ih =>
    obtain ⟨trial, target⟩ := job
    simp only [runPhaseTerm, List.foldr_cons, List.map_cons, Bind.bind, program_rewire_bind]
    congr 1
    funext estimate
    cases estimate with
    | none => rfl
    | some estimate =>
      dsimp only
      split
      · rw [program_rewire_bind, fusionStep_rewire]
        congr 1
        funext sign
        cases sign
        · rfl
        · exact ih _ _
      · exact ih _ _

/-- Controller steps following a trial use its estimate and the retained target wire. -/
def phaseAttemptNext (J : ℕ) (coefficient : ℚ) (accumulator target : Fin n)
    (distinct : accumulator ≠ target) (header running : ZMod order)
    (later : ZMod order → ZMod order → Program b width n (Option (ZMod order))) :
    Option (ZMod order) → Program b width n (Option (ZMod order)) :=
  fun estimate => match estimate with
  | none => pure none
  | some estimate =>
    if phaseFilter J (running + estimate) coefficient then do
      let sign ← fusionStep accumulator target distinct
      let change := fusionSign sign estimate
      if sign then later (header + change) (running + change) else pure (some (header + change))
    else later header running

theorem phaseAttemptNext_rewire (wires : Fin n ↪ Fin total)
    (J : ℕ) (coefficient : ℚ) (accumulator target : Fin n) (distinct : accumulator ≠ target)
    (header running : ZMod order)
    (later : ZMod order → ZMod order → Program b width n (Option (ZMod order)))
    (estimate : Option (ZMod order)) :
    (phaseAttemptNext J coefficient accumulator target distinct header running later estimate).rewire wires =
      phaseAttemptNext J coefficient (wires accumulator) (wires target)
        (fun h => distinct (wires.injective h)) header running
        (fun h r => (later h r).rewire wires) estimate := by
  cases estimate with
  | none => rfl
  | some estimate =>
    simp only [phaseAttemptNext]
    split
    · simp only [Bind.bind, program_rewire_bind, fusionStep_rewire]
      congr 1
      funext sign
      cases sign <;> rfl
    · rfl

/-- If the remainder of the term and the remaining terms fit in the retained register,
then so does the continuation immediately after the designated trial. -/
theorem runPhaseTerm_cons_bind_rewire (wires : Fin n ↪ Fin total)
    (J : ℕ) (coefficient : ℚ) (accumulator target : Fin n) (distinct : accumulator ≠ target)
    (trial : Program b width total (Option (ZMod order)))
    (attempts : List (Program b width n (Option (ZMod order)) × {i : Fin n // accumulator ≠ i}))
    (header running : ZMod order)
    (finish : Option (ZMod order) → Program b width n (Option (ZMod order))) :
    (runPhaseTerm J coefficient (wires accumulator)
      ((trial, ⟨wires target, fun h => distinct (wires.injective h)⟩) ::
        (attempts.map fun (p, q) => (p.rewire wires,
          ⟨wires q.val, fun h => q.property (wires.injective h)⟩)))
      header running).bind (fun a => (finish a).rewire wires) =
      trial.bind (fun estimate =>
        ((phaseAttemptNext J coefficient accumulator target distinct header running
          (runPhaseTerm J coefficient accumulator attempts) estimate).bind finish).rewire wires) := by
  change (trial.bind (phaseAttemptNext J coefficient (wires accumulator) (wires target)
    _ header running _)).bind _ = _
  rw [show (trial.bind (phaseAttemptNext J coefficient (wires accumulator) (wires target)
    _ header running _)).bind (fun a => (finish a).rewire wires) =
    trial.bind (fun a => (phaseAttemptNext J coefficient (wires accumulator) (wires target)
      _ header running _ a).bind (fun h => (finish h).rewire wires)) from
    bind_assoc (m := Program b width total) _ _ _]
  congr 1
  funext estimate
  rw [program_rewire_bind, phaseAttemptNext_rewire]
  congr 2
  funext h r
  exact (runPhaseTerm_rewire wires J coefficient accumulator attempts h r).symm

/-- The retained layout after a trial contains every wire not allocated to that trial.
Lift the accumulator through this layout so the phase loop can keep using its original index. -/
noncomputable def liftedAccumulator (first : Fin k ↪ Fin total) (accumulator : Fin total)
    (outside : ∀ i, first i ≠ accumulator) : Fin (1 + outsideWireCount first) :=
  outsideEmbedding first (oneWire accumulator) (fun i _ => outside i) 1 0

theorem liftedAccumulator_keepWithOutside (first : Fin k ↪ Fin total)
    (trialTarget : Fin k) (accumulator : Fin total) (outside : ∀ i, first i ≠ accumulator) :
    keepWithOutside (oneWire trialTarget) first (liftedAccumulator first accumulator outside) = accumulator :=
  DFunLike.congr_fun (outsideEmbedding_keepWithOutside (oneWire trialTarget) first
    (oneWire accumulator) (fun i _ => outside i)) 0

theorem liftedAccumulator_ne_target (first : Fin k ↪ Fin total) (trialTarget : Fin k)
    (accumulator : Fin total) (outside : ∀ i, first i ≠ accumulator) :
    liftedAccumulator first accumulator outside ≠ Fin.castAdd (outsideWireCount first) (0 : Fin 1) := by
  intro h
  have he := congrArg (keepWithOutside (oneWire trialTarget) first) h
  rw [liftedAccumulator_keepWithOutside, keepWithOutside_left] at he
  exact outside trialTarget he.symm

/-- Start one term attempt on a full fresh trial block, and project the rest of that
attempt to the retained layout. Future trials and terms can execute in their original
layout after the trial substitution has padded the ignored wires. -/
theorem substitutePhaseAttempt (labelLaw : Statements.lem_g_label) (D : G.GroupAction b)
    (pair : PointPair D.Point) (shift : D.Group) (hidden : HasHiddenShift D pair shift)
    (first : Fin (rawTrialQubits b D.pointBits) ↪ Fin total)
    (initial : Density (QWord total)) (fresh : FreshOn first initial)
    (accumulator : Fin total) (off : ∀ i, first i ≠ accumulator)
    (J : ℕ) (coefficient : ℚ) (header running : D.Group)
    :
    let acc := liftedAccumulator first accumulator off
    let target := Fin.castAdd (outsideWireCount first) (0 : Fin 1)
    let keep := keepWithOutside (oneWire (rawTrialWire b D.pointBits)) first
    ∀ (attempts : List (Program b D.pointBits (1 + outsideWireCount first) (Option D.Group) ×
      {wire : Fin (1 + outsideWireCount first) // acc ≠ wire}))
    (finish : Option D.Group → Program b D.pointBits (1 + outsideWireCount first) (Option D.Group))
    (hstop : finish none = .done none)
    (honly : ∀ e, G.Program.OnlyAction ((phaseAttemptNext J coefficient acc target
      (liftedAccumulator_ne_target first (rawTrialWire b D.pointBits) accumulator off)
      header running (runPhaseTerm J coefficient acc attempts) e).bind finish)),
    let next := fun e => (phaseAttemptNext J coefficient acc target
      (liftedAccumulator_ne_target first (rawTrialWire b D.pointBits) accumulator off)
      header running (runPhaseTerm J coefficient acc attempts) e).bind finish
    let firstTrial := ((rawTrialProcedure D pair).program.rewire first,
      (⟨first (rawTrialWire b D.pointBits), fun h => off _ h.symm⟩ :
        {wire : Fin total // accumulator ≠ wire}))
    let remaining := attempts.map fun (p, w) => (p.rewire keep,
      (⟨keep w.val, fun h => w.property
        (keep.injective ((liftedAccumulator_keepWithOutside first
          (rawTrialWire b D.pointBits) accumulator off).trans h))⟩ :
        {wire : Fin total // accumulator ≠ wire}))
    let law := rawTrialOutputLaw D pair
    let failure := ((law.map Prod.fst) none).toReal
    let probability : Set.Icc (0 : ℝ) 1 := ⟨failure, ENNReal.toReal_nonneg, by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (law.map Prod.fst) none)⟩
    let ensemble := (PMF.coin probability).bind fun failed? =>
      if failed? then PMF.pure (none, Density.basis (fun _ => false)) else trialSuccessEnsemble b shift
    let outside := (initial.reindex (splitEquiv first).symm).discardFirst
    let install := fun state : Density (QWord 1) =>
      (((state.tensor (Density.basis (fun _ => false))).reindex
        (splitEquiv (oneWire (rawTrialWire b D.pointBits)))).tensor outside).reindex (splitEquiv first)
    PrimitiveCode.recordedState (runQubitOutput D .exact
      ((runPhaseTerm J coefficient accumulator (firstTrial :: remaining) header running).bind
        (fun o => (finish o).rewire keep)) accumulator initial) =
      PrimitiveCode.recordedState (ensemble.bind fun (a, state) =>
        runQubitOutput D .exact ((next a).rewire keep) accumulator (install state)) := by
  classical
  intro acc target keep attempts finish hstop honly
  dsimp only
  have ha : keep acc = accumulator := liftedAccumulator_keepWithOutside first _ accumulator off
  have ht : keep target = first (rawTrialWire b D.pointBits) := keepWithOutside_left _ _ _
  have h := runPhaseTerm_cons_bind_rewire keep J coefficient acc target
    (liftedAccumulator_ne_target first (rawTrialWire b D.pointBits) accumulator off)
    ((rawTrialProcedure D pair).program.rewire first) attempts header running finish
  have hn : (phaseAttemptNext J coefficient acc target
    (liftedAccumulator_ne_target first (rawTrialWire b D.pointBits) accumulator off)
    header running (runPhaseTerm J coefficient acc attempts) none).bind finish = .done none :=
    hstop
  have hsub := substituteRawTrial_full labelLaw D pair shift hidden first initial fresh _ honly hn acc
  dsimp only at hsub
  have hprogram (a t : Fin total) (ea : keep acc = a) (et : keep target = t) :
      (runPhaseTerm J coefficient a
        ((((rawTrialProcedure D pair).program.rewire first),
          ⟨t, fun he => liftedAccumulator_ne_target first (rawTrialWire b D.pointBits)
            accumulator off (keep.injective (ea.trans (he.trans et.symm)))⟩) ::
          (attempts.map fun (p, w) => (p.rewire keep,
            ⟨keep w.val, fun he => w.property (keep.injective (ea.trans he))⟩)))
        header running).bind (fun o => (finish o).rewire keep) =
        ((rawTrialProcedure D pair).program.rewire first).bind
          (fun e => ((phaseAttemptNext J coefficient acc target
            (liftedAccumulator_ne_target first (rawTrialWire b D.pointBits) accumulator off)
            header running (runPhaseTerm J coefficient acc attempts) e).bind finish).rewire keep) := by
    subst a
    subst t
    exact h
  rw [hprogram accumulator _ ha ht]
  simpa only [show keepWithOutside (oneWire (rawTrialWire b D.pointBits)) first acc =
    accumulator from ha] using hsub

end LevelledHE.Lib.GTransition

end
