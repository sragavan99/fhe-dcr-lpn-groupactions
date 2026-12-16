module

public import LevelledHE.Lib.GRead.LanePlacement

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Lib.GInfra Cslib.Quantum
open P2 (Density QWord OutsideWires oneWire splitWord)

variable {n coins : ℕ}

private abbrev OutsideIndex {k n : ℕ} (e : Fin k ↪ Fin n) := { j // ¬ ∃ i, e i = j }

/-- A wire in the Phase prefix is distinct from any wire in the coin suffix. -/
theorem castAdd_ne_natAdd (a : Fin n) (i : Fin coins) :
    Fin.castAdd coins a ≠ Fin.natAdd n i := by
  intro h
  have hv : a.val = n + i.val := congrArg Fin.val h
  omega

/-- Select the Phase accumulator and every wire in the reserved coin suffix. -/
def laneSuffixRegister (a : Fin n) (coins : ℕ) : Fin (1 + coins) ↪ Fin (n + coins) :=
  laneRegister (Fin.castAdd coins a) (Fin.natAddEmb n) (castAdd_ne_natAdd a)

private theorem laneSuffixRegister_left (a : Fin n) (i : Fin 1) :
    laneSuffixRegister a coins (Fin.castAdd coins i) = Fin.castAdd coins a := by
  rw [show i = 0 from Subsingleton.elim _ _]
  exact laneRegister_acc _ _ _

private theorem laneSuffixRegister_right (a : Fin n) (i : Fin coins) :
    laneSuffixRegister a coins (Fin.natAdd 1 i) = Fin.natAdd n i :=
  congrArg (fun e : Fin coins ↪ Fin (n + coins) => e i) (laneRegister_coin _ _ (castAdd_ne_natAdd a))

private def laneOutsideIndex (a : Fin n) (coins : ℕ) :
    OutsideIndex (oneWire a) → OutsideIndex (laneSuffixRegister a coins) := fun j =>
  ⟨Fin.castAdd coins j.val, by
    rintro ⟨i, hi⟩
    cases i using Fin.addCases with
    | left i =>
      rw [laneSuffixRegister_left] at hi
      exact j.property ⟨i, (Fin.castAddEmb coins).injective hi⟩
    | right i =>
      rw [laneSuffixRegister_right] at hi
      exact castAdd_ne_natAdd j.val i hi.symm⟩

private theorem laneOutsideIndex_bijective (a : Fin n) (coins : ℕ) :
    Function.Bijective (laneOutsideIndex a coins) := by
  constructor
  · intro i j h
    apply Subtype.ext
    exact (Fin.castAddEmb coins).injective (congrArg Subtype.val h)
  · rintro ⟨j, hj⟩
    cases j using Fin.addCases with
    | left i =>
      refine ⟨⟨i, ?_⟩, rfl⟩
      rintro ⟨k, hk⟩
      exact hj ⟨Fin.castAdd coins k, (laneSuffixRegister_left a k).trans
        (congrArg (Fin.castAdd coins) hk)⟩
    | right i => exact (hj ⟨Fin.natAdd 1 i, laneSuffixRegister_right a i⟩).elim

private noncomputable def laneOutsideEquiv (a : Fin n) (coins : ℕ) :
    OutsideWires (laneSuffixRegister a coins) ≃ OutsideWires (oneWire a) :=
  Equiv.arrowCongr (Equiv.ofBijective _ (laneOutsideIndex_bijective a coins)).symm
    (Equiv.refl Bool)

private theorem phaseWord_of_laneSplit (a : Fin n) (x : QWord (1 + coins))
    (v : OutsideWires (laneSuffixRegister a coins)) :
    (splitEquiv (Fin.castAddEmb coins) ((splitEquiv (laneSuffixRegister a coins)).symm (x, v))).1 =
      (splitEquiv (oneWire a)).symm ((splitWord 1 coins x).1, laneOutsideEquiv a coins v) := by
  classical
  apply (splitEquiv (oneWire a)).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    change (splitEquiv (laneSuffixRegister a coins)).symm (x, v) (Fin.castAdd coins a) =
      x (Fin.castAdd coins i)
    rw [← laneSuffixRegister_left a i]
    exact splitEquiv_symm_apply_wire _ _ _ _
  · funext j
    change (splitEquiv (laneSuffixRegister a coins)).symm (x, v) (Fin.castAdd coins j.val) =
      v (laneOutsideIndex a coins j)
    exact splitEquiv_symm_apply_of_not _ _ _ _ (laneOutsideIndex a coins j).property

private theorem coins_of_laneSplit_zero_iff (a : Fin n) (x : QWord (1 + coins))
    (v : OutsideWires (laneSuffixRegister a coins)) :
    (splitEquiv (Fin.castAddEmb coins) ((splitEquiv (laneSuffixRegister a coins)).symm (x, v))).2 =
      (fun _ => false) ↔ (splitWord 1 coins x).2 = (fun _ => false) := by
  classical
  have h (i : Fin coins) :
      (splitEquiv (laneSuffixRegister a coins)).symm (x, v) (Fin.natAdd n i) =
        (splitWord 1 coins x).2 i := by
    rw [← laneSuffixRegister_right a i]
    exact splitEquiv_symm_apply_wire _ _ _ _
  constructor
  · intro hz
    funext i
    let j : OutsideIndex (Fin.castAddEmb coins : Fin n ↪ Fin (n + coins)) :=
      ⟨Fin.natAdd n i, fun ⟨a, ha⟩ => castAdd_ne_natAdd a i ha⟩
    exact (h i).symm.trans (congrFun hz j)
  · intro hz
    funext j
    obtain ⟨j, hj⟩ := j
    cases j using Fin.addCases with
    | left i => exact (hj ⟨i, rfl⟩).elim
    | right i => exact (h i).trans (congrFun hz i)

/-- The lane receives the retained Phase qubit and the independent fresh coin register. -/
theorem placedMarginal_laneSuffixRegister (a : Fin n) (coins : ℕ) (ρ : Density (QWord n)) :
    let phaseWires : Fin n ↪ Fin (n + coins) := Fin.castAddEmb coins
    let σ : Density (OutsideWires phaseWires) := Density.basis (fun _ => false)
    placedMarginal (laneSuffixRegister a coins) ((ρ.tensor σ).reindex (splitEquiv phaseWires)) =
      ((retainQubit a ρ).tensor (Density.basis (fun _ => false))).reindex (splitWord 1 coins) := by
  classical
  dsimp only
  apply Subtype.ext
  ext i j
  let phaseWires : Fin n ↪ Fin (n + coins) := Fin.castAddEmb coins
  let layout := splitEquiv phaseWires
  let lane := laneSuffixRegister a coins
  let φ := splitEquiv lane
  let σ : Density (OutsideWires phaseWires) := Density.basis (fun _ => false)
  let τ : Density (QWord coins) := Density.basis (fun _ => false)
  let phase := splitEquiv (oneWire a)
  let word := splitWord 1 coins
  change partialTraceRight _ i j = _
  rw [partialTraceRight_apply]
  change (∑ v : OutsideWires lane,
      ρ.val (layout (φ.symm (i, v))).1 (layout (φ.symm (j, v))).1 *
        σ.val (layout (φ.symm (i, v))).2 (layout (φ.symm (j, v))).2) =
    partialTraceRight (ρ.reindex phase.symm).val (word i).1 (word j).1 *
      τ.val (word i).2 (word j).2
  have hcoin (x y : QWord (1 + coins)) (v : OutsideWires lane) :
      σ.val (layout (φ.symm (x, v))).2 (layout (φ.symm (y, v))).2 =
        τ.val (word x).2 (word y).2 := by
    simp only [σ, τ, Sanity.P2.Quantum.basis_entry, layout, phaseWires, φ, lane, word,
      coins_of_laneSplit_zero_iff]
  rw [partialTraceRight_apply, Finset.sum_mul]
  refine Fintype.sum_equiv (laneOutsideEquiv a coins) _ _ ?_
  intro v
  rw [hcoin]
  change ρ.val
      (splitEquiv (Fin.castAddEmb coins) ((splitEquiv (laneSuffixRegister a coins)).symm (i, v))).1
      (splitEquiv (Fin.castAddEmb coins) ((splitEquiv (laneSuffixRegister a coins)).symm (j, v))).1 *
        τ.val (word i).2 (word j).2 = _
  rw [phaseWord_of_laneSplit, phaseWord_of_laneSplit]
  rfl

/-- Support on the original Phase inputs suffices for the composed program. -/
theorem phaseLaneProcedure_supported (p : Grid) (D : GroupAction p.b) (J v : ℕ)
    (terms : List (P2.PointPair D.Point × ℚ))
    (hp : (phaseProcedure D J v terms).program.SupportedCalls D.toGroupAction
      (phaseProcedure D J v terms).initialState) :
    (phaseLaneProcedure p D J v terms).program.SupportedCalls D.toGroupAction
      (phaseLaneProcedure p D J v terms).initialState := by
  let raw := terms.map fun (pair, coefficient) => (G.encodePointPair D pair, coefficient)
  let n := phaseQubits p.b D.pointBits J v raw.length
  let phaseWires : Fin n ↪ Fin (n + laneCoinQubits p) := Fin.castAddEmb (laneCoinQubits p)
  let σ : Density (OutsideWires phaseWires) := Density.basis (fun _ => false)
  let prog := phaseProgramRaw p.b D.order D.pointBits J v raw
  let initial : Density (QWord n) := Density.basis (fun _ => false)
  change prog.SupportedCalls D.toGroupAction initial at hp
  have placed : (prog.rewire phaseWires).SupportedCalls D.toGroupAction
      ((initial.tensor σ).reindex (splitEquiv phaseWires)) :=
    (supportedCalls_rewire D.toGroupAction prog phaseWires initial σ).mpr hp
  have hb : (initial.tensor σ).reindex (splitEquiv phaseWires) = Density.basis (fun _ => false) :=
    density_basis_split phaseWires (fun _ => false)
  rw [hb] at placed
  unfold phaseLaneProcedure phaseLaneProgramRaw
  apply supportedCalls_bind D placed
  intro header state
  cases header with
  | none => trivial
  | some header => exact supportedCalls_of_zero_primitives D (zero_primitives_completeLane _ _ _ _ _) _

set_option backward.isDefEq.respectTransparency false in
/-- Phase followed by the placed lane continuation has the standalone lane law
conditional on its header and qubit. -/
theorem phaseLaneProcedure_result (p : Grid) (D : GroupAction p.b) (J v : ℕ)
    (terms : List (P2.PointPair D.Point × ℚ)) (s : FixedSchedule p.b D.pointBits) :
    (G.Procedure.runWithSchedule D s (phaseLaneProcedure p D J v terms)).map Prod.snd =
      (phaseOutputLaw D s J v terms).bind (fun (header, qubit) =>
        match header with
        | none => PMF.pure (zeroLane p)
        | some header => formLaneLaw p D header qubit) := by
  classical
  let raw := terms.map fun (pair, coefficient) => (G.encodePointPair D pair, coefficient)
  let n := phaseQubits p.b D.pointBits J v raw.length
  let a := phaseAccumulator p.b D.pointBits J v raw.length
  let phaseWires : Fin n ↪ Fin (n + laneCoinQubits p) := Fin.castAddEmb (laneCoinQubits p)
  let σ : Density (OutsideWires phaseWires) := Density.basis (fun _ => false)
  let prog := phaseProgramRaw p.b D.order D.pointBits J v raw
  let initial : Density (QWord n) := Density.basis (fun _ => false)
  let next (header : Option D.Group) : P2.Program p.b D.pointBits (n + laneCoinQubits p) (Lane p) :=
    match header with
    | none => pure (zeroLane p)
    | some h => completeLane p D.order h.val (phaseWires a) (Fin.natAddEmb n)
  unfold G.Procedure.runWithSchedule
  rw [PMF.map_comp]
  have hmap : (Prod.snd ∘ (fun (h, _, a, _) => (h, a) :
      List Bool × List Bool × Lane p ×
        Density (QWord (phaseLaneProcedure p D J v terms).qubits) → List Bool × Lane p)) =
      (fun x => x.2.2.1) := by
    funext x
    rcases x with ⟨_, _, _, _⟩
    rfl
  rw [hmap]
  have hprog : (phaseLaneProcedure p D J v terms).program = (prog.rewire phaseWires).bind next := by
    unfold phaseLaneProcedure phaseLaneProgramRaw
    simp only [Bind.bind]
    congr 1
    funext output
    cases output <;> rfl
  rw [hprog]
  change (G.Program.runJoint D s ((prog.rewire phaseWires).bind next)
    (Density.basis (fun _ => false))).map (fun x => x.2.2.1) = _
  have hb : (initial.tensor σ).reindex (splitEquiv phaseWires) = Density.basis (fun _ => false) :=
    density_basis_split phaseWires (fun _ => false)
  rw [← hb]
  unfold G.Program.runJoint
  rw [runJointFrom_bind, PMF.map_bind]
  change ((G.Program.runJoint D s (prog.rewire phaseWires)
    ((initial.tensor σ).reindex (splitEquiv phaseWires))).bind _ : PMF (Lane p)) = _
  rw [runJoint_rewire, PMF.bind_map]
  unfold phaseOutputLaw runQubitOutput
  rw [PMF.bind_map]
  congr 1
  funext result
  obtain ⟨history, record, header, ρ⟩ := result
  cases header with
  | none => simp [Function.comp_apply, next, Pure.pure, G.Program.runJointFrom]
  | some header =>
    have hd : ∀ i : Fin (laneCoinQubits p), phaseWires a ≠ Fin.natAddEmb n i :=
      castAdd_ne_natAdd a
    change (G.Program.runJointFrom D.coherentGate s
      (completeLane p D.order header.val (phaseWires a) (Fin.natAddEmb n))
      ((ρ.tensor σ).reindex (splitEquiv phaseWires)) history record).map (fun x => x.2.2.1) =
        formLaneLaw p D header (retainQubit a ρ)
    rw [runJointFrom_completeLane_result p D s header (phaseWires a) (Fin.natAddEmb n) hd]
    change (G.Program.runJoint D .exact (formLaneProgram p D.order D.pointBits header.val)
      (placedMarginal (laneSuffixRegister a (laneCoinQubits p))
        ((ρ.tensor σ).reindex (splitEquiv phaseWires)))).map (fun x => x.2.2.1) = _
    rw [placedMarginal_laneSuffixRegister]
    unfold formLaneLaw G.Program.runController
    rw [PMF.map_comp]
    rfl

end LevelledHE.Lib.GRead

end
