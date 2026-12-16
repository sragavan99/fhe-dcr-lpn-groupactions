module

public import LevelledHE.Lib.GTransition.TrialMarginal
public import LevelledHE.Lib.GTransition.Fresh
public import LevelledHE.Statements.lem_g_label
public import LevelledHE.Lib.GTransition.RecordedContinuation
public import LevelledHE.Lib.GTransition.Mixture
public import LevelledHE.Lib.GSetup.ScheduleHybrid
public import LevelledHE.Lib.GLevelled.FiniteSupport

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G Cslib.Probability Cslib.Quantum
open P2 (Density QWord OutsideWires PrimitiveCode)
open scoped Kronecker
open GSetup (HasPOVMSemantics runProjected runProjected_hasPOVMSemantics runJointFrom_map_eq_projected
  optionalQubit_hasPOVMSemantics)

theorem runQubitOutput_rewire_exact_marginal {b n total : ℕ} {A : Type}
    (D : GroupAction b) (p : P2.Program b D.pointBits n (Option A)) (wires : Fin n ↪ Fin total)
    (wire : Fin n) (ρ : Density (QWord total)) :
    runQubitOutput D .exact (p.rewire wires) (wires wire) ρ =
      runQubitOutput D .exact p wire (GRead.placedMarginal wires ρ) := by
  unfold runQubitOutput G.Program.runJoint
  rw [← runJointFrom_rewire_exact_marginal, PMF.map_comp]
  congr 1
  funext ⟨history, record, result, post⟩
  simp only [Function.comp_apply]
  congr 1
  split
  · change GRead.placedMarginal ((P2.oneWire wire).trans wires) post = _
    exact (placedMarginal_trans (P2.oneWire wire) wires post).symm
  · rfl

theorem runQubitOutput_hasPOVMSemantics {b n : ℕ} {A : Type}
    (D : GroupAction b) (p : P2.Program b D.pointBits n (Option A))
    (honly : G.Program.OnlyAction p) (wire : Fin n) :
    HasPOVMSemantics (fun ρ => runQubitOutput D .exact p wire ρ) := by
  have hrun := runProjected_hasPOVMSemantics D .exact p [] honly
  have hnext : ∀ x : List Bool × Option A, HasPOVMSemantics
      (fun ρ : Density (QWord n) => PMF.pure
        (x.2, if x.2.isSome then retainQubit wire ρ else Density.basis (fun _ => false))) := by
    intro x
    simpa only [PMF.pure_map] using
      (optionalQubit_hasPOVMSemantics wire x.2).map (fun _ => x.2)
  have h := hrun.bind hnext
  convert h using 1
  funext ρ
  rw [PMF.bind_map]
  change runQubitOutput D .exact p wire ρ = (runProjected D .exact p ρ []).map _
  rw [runQubitOutput_eq_runController_map]
  congr 1
  exact runJointFrom_map_eq_projected D .exact p ρ [] []

theorem runQubitOutput_finite_support {b n : ℕ} {A : Type} (D : GroupAction b)
    (p : P2.Program b D.pointBits n (Option A)) (wire : Fin n) (ρ : Density (QWord n)) :
    (runQubitOutput D .exact p wire ρ).support.Finite := by
  unfold runQubitOutput G.Program.runJoint
  rw [PMF.support_map]
  exact (GLevelled.finite_runJointFrom_support D.coherentGate .exact p ρ [] []).image _

/-- Once a trial has produced its estimate, the subsequent exact program can replace its
retained qubit by any recorded-state-equivalent ensemble. No wire discarded by the trial is
read by that continuation. -/
theorem substituteTrial_continuation {A B : Type} [DecidableEq A] [DecidableEq B]
    {b n total : ℕ} (D : GroupAction b) (trialWires : Fin n ↪ Fin total) (trialWire : Fin n)
    (P : PMF (A × Density (QWord n))) (Q : PMF (A × Density (QWord 1)))
    (hP : P.support.Finite) (hQ : Q.support.Finite)
    (heq : PrimitiveCode.recordedState (P.map fun (a, state) => (a, retainQubit trialWire state)) =
      PrimitiveCode.recordedState Q)
    (outside : Density (OutsideWires trialWires))
    (next : A → P2.Program b D.pointBits (1 + outsideWireCount trialWires) (Option B))
    (hnext : ∀ a, G.Program.OnlyAction (next a))
    (wire : Fin (1 + outsideWireCount trialWires)) :
    let keep := keepWithOutside (P2.oneWire trialWire) trialWires
    PrimitiveCode.recordedState (P.bind fun (a, state) =>
      runQubitOutput D .exact ((next a).rewire keep) (keep wire)
        ((state.tensor outside).reindex (splitEquiv trialWires))) =
    PrimitiveCode.recordedState (Q.bind fun (a, state) =>
      runQubitOutput D .exact (next a) wire ((state.tensor outside).reindex (keepWithOutsideSplit trialWires))) := by
  dsimp only
  let keep := keepWithOutside (P2.oneWire trialWire) trialWires
  let e := keepWithOutsideSplit (k := 1) trialWires
  let finish (a : A) (state : Density (QWord 1)) :=
    runQubitOutput D .exact (next a) wire ((state.tensor outside).reindex e)
  have hfinish (a : A) : HasPOVMSemantics (finish a) := by
    have happend := appendDensity_hasPOVMSemantics (ι := QWord 1) () outside
    have hreindex := (HasPOVMSemantics.reindex () e)
    simpa only [PMF.pure_bind, finish] using
      (happend.bind fun _ => hreindex.bind fun _ => runQubitOutput_hasPOVMSemantics D _ (hnext a) wire)
  have hmodel : (P.bind fun (a, state) =>
      runQubitOutput D .exact ((next a).rewire keep) (keep wire)
        ((state.tensor outside).reindex (splitEquiv trialWires))) =
      (P.map fun (a, state) => (a, retainQubit trialWire state)).bind (fun (a, state) => finish a state) := by
    rw [PMF.bind_map]
    congr 1
    funext ⟨a, state⟩
    change runQubitOutput D .exact ((next a).rewire keep) (keep wire)
      ((state.tensor outside).reindex (splitEquiv trialWires)) = finish a (retainQubit trialWire state)
    rw [runQubitOutput_rewire_exact_marginal, placedMarginal_keepWithOutside]
    rfl
  rw [hmodel]
  refine recordedState_bind_congr _ _ ?_ hQ heq finish hfinish (fun a state => ?_)
  · rw [PMF.support_map]
    exact hP.image _
  · exact runQubitOutput_finite_support D _ _ _


/-- Earlier records are carried through the exact run but do not change the final result
and retained state of the continuation. -/
theorem runQubitOutput_bind {A B : Type} {b n : ℕ} (D : GroupAction b)
    (p : P2.Program b D.pointBits n A) (next : A → P2.Program b D.pointBits n (Option B))
    (wire : Fin n) (state : Density (QWord n)) :
    runQubitOutput D .exact (p.bind next) wire state =
      (G.Program.runJoint D .exact p state).bind fun (_, _, a, post) =>
        runQubitOutput D .exact (next a) wire post := by
  unfold runQubitOutput G.Program.runJoint
  rw [GInfra.runJointFrom_bind, PMF.map_bind]
  congr 1
  funext ⟨history, record, a, post⟩
  dsimp only
  have hprefix := GInfra.runJointFrom_prefix D.coherentGate .exact (next a) post [] [] history record
  rw [List.append_nil, List.append_nil] at hprefix
  rw [hprefix, PMF.map_comp]
  rfl

private theorem retainQubit_zero {n : ℕ} (wire : Fin n) :
    retainQubit wire (Density.basis (fun _ => false)) = Density.basis (fun _ => false) := by
  classical
  unfold retainQubit
  rw [Sanity.P2.Quantum.reindex_basis, Equiv.symm_symm]
  change (Density.basis ((fun _ => false), (fun _ => false))).discardSecond = _
  rw [← Sanity.P2.Quantum.tensor_basis, GInfra.density_discardSecond_tensor]

set_option backward.isDefEq.respectTransparency false in
/-- Unobserved trial registers can be replaced by blank wires when a continuation only
touches the retained trial qubit and the outside reference. -/
theorem substituteRawTrial_continuation (labelLaw : Statements.lem_g_label)
    {b total : ℕ} {A : Type} [DecidableEq A] (D : GroupAction b) (pair : P2.PointPair D.Point)
    (shift : D.Group) (hidden : HasHiddenShift D pair shift)
    (wires : Fin (rawTrialQubits b D.pointBits) ↪ Fin total)
    (initial : Density (QWord total)) (fresh : FreshOn wires initial)
    (next : Option D.Group → P2.Program b D.pointBits (1 + outsideWireCount wires) (Option A))
    (hnext : ∀ a, G.Program.OnlyAction (next a))
    (hstop : next none = .done none) (output : Fin (1 + outsideWireCount wires)) :
    let proc := rawTrialProcedure D pair
    let wire := rawTrialWire b D.pointBits
    let keep := keepWithOutside (P2.oneWire wire) wires
    let law := rawTrialOutputLaw D pair
    let failure := ((law.map Prod.fst) none).toReal
    let failed : PMF (Option D.Group × Density (QWord 1)) := PMF.pure (none, Density.basis (fun _ => false))
    let probability : Set.Icc (0 : ℝ) 1 := ⟨failure, ENNReal.toReal_nonneg,
      by simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (law.map Prod.fst) none)⟩
    let ensemble := (PMF.coin probability).bind fun failed? =>
      if failed? then failed else trialSuccessEnsemble b shift
    let outside := (initial.reindex (splitEquiv wires).symm).discardFirst
    PrimitiveCode.recordedState
      (runQubitOutput D .exact ((proc.program.rewire wires).bind fun a => (next a).rewire keep)
        (keep output) initial) =
      PrimitiveCode.recordedState
        (ensemble.bind fun (a, state) => runQubitOutput D .exact (next a) output
          ((state.tensor outside).reindex (keepWithOutsideSplit wires))) := by
  classical
  dsimp only
  let proc := rawTrialProcedure D pair
  let wire := rawTrialWire b D.pointBits
  let keep := keepWithOutside (P2.oneWire wire) wires
  let basis : Density (QWord (rawTrialQubits b D.pointBits)) := Density.basis (fun _ => false)
  let prog : P2.Program b D.pointBits (rawTrialQubits b D.pointBits) (Option D.Group) := proc.program
  let run := G.Program.runJoint D .exact prog basis
  let input (z : List Bool × List Bool × Option D.Group × Density (QWord (rawTrialQubits b D.pointBits))) :=
    (z.2.2.1, if z.2.2.1.isSome then z.2.2.2 else basis)
  let p := run.map input
  let law := rawTrialOutputLaw D pair
  let fail := ((law.map Prod.fst) none).toReal
  let probability : Set.Icc (0 : ℝ) 1 := ⟨fail, ENNReal.toReal_nonneg,
    by simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (law.map Prod.fst) none)⟩
  let failed : PMF (Option D.Group × Density (QWord 1)) := PMF.pure (none, Density.basis (fun _ => false))
  let q := (PMF.coin probability).bind fun failed? => if failed? then failed else trialSuccessEnsemble b shift
  have hp : p.support.Finite := by
    rw [PMF.support_map]
    exact (GLevelled.finite_runJointFrom_support D.coherentGate .exact prog basis [] []).image _
  have hq : q.support.Finite := by
    rw [PMF.support_bind]
    apply (Set.toFinite (PMF.coin probability).support).biUnion
    intro flag _
    cases flag
    · change (trialSuccessEnsemble b shift).support.Finite
      unfold trialSuccessEnsemble
      rw [PMF.support_bind]
      apply (Set.toFinite _).biUnion
      intro label _
      rw [PMF.support_map]
      exact (Set.toFinite _).image _
    · simp [failed]
  have hpmf : p.map (fun (a, state) => (a, retainQubit wire state)) = law := by
    rw [PMF.map_comp]
    unfold law rawTrialOutputLaw runQubitOutput
    congr 1
    funext ⟨h, r, a, state⟩
    change (a, retainQubit wire (if a.isSome then state else basis)) =
      (a, if a.isSome then retainQubit wire state else Density.basis (fun _ => false))
    congr 1
    cases a
    · exact retainQubit_zero wire
    · rfl
  have hr : PrimitiveCode.recordedState (p.map fun (a, state) => (a, retainQubit wire state)) =
      PrimitiveCode.recordedState q := by
    rw [hpmf, recordedState_coin]
    exact (labelLaw b D pair shift hidden).2.2.1
  obtain ⟨outside, hinitial⟩ := fresh.split_zero
  have hrest : (initial.reindex (splitEquiv wires).symm).discardFirst = outside := by
    rw [hinitial, GInfra.density_reindex_trans, Equiv.symm_trans_self, GInfra.density_reindex_refl]
    apply Subtype.ext
    change partialTraceLeft (_ ⊗ₖ _) = _
    rw [partialTraceLeft_kronecker, (Density.basis (fun _ : Fin (rawTrialQubits b D.pointBits) => false)).property.trace_eq_one,
      one_smul]
  rw [hrest, hinitial, runQubitOutput_bind]
  change PrimitiveCode.recordedState ((G.Program.runJoint D .exact (prog.rewire wires)
    ((basis.tensor outside).reindex (splitEquiv wires))).bind fun (_, _, a, post) =>
      runQubitOutput D .exact ((next a).rewire keep) (keep output) post) = _
  rw [GInfra.runJoint_rewire D wires .exact prog basis outside, PMF.bind_map]
  have hinput :
      (run.bind fun z =>
        runQubitOutput D .exact ((next z.2.2.1).rewire keep) (keep output)
          ((z.2.2.2.tensor outside).reindex (splitEquiv wires))) =
      (p.bind fun (a, state) =>
        runQubitOutput D .exact ((next a).rewire keep) (keep output)
          ((state.tensor outside).reindex (splitEquiv wires))) := by
    rw [PMF.bind_map]
    congr 1
    funext ⟨h, r, a, state⟩
    cases a with
    | none => simp only [input, Function.comp_apply, hstop, P2.Program.rewire, runQubitOutput,
        G.Program.runJoint, G.Program.runJointFrom, PMF.pure_map, Option.isSome_none, Bool.false_eq_true, ite_false]
    | some a => rfl
  trans PrimitiveCode.recordedState (run.bind fun z =>
    runQubitOutput D .exact ((next z.2.2.1).rewire keep) (keep output)
      ((z.2.2.2.tensor outside).reindex (splitEquiv wires)))
  · congr 2
  rw [hinput]
  exact substituteTrial_continuation D wires wire p q hp hq hr outside next hnext output


/-- The one-trial replacement restores a register of the original size by padding only
the trial's discarded wires. The continuation can then keep its original layout. -/
theorem substituteRawTrial_full (labelLaw : Statements.lem_g_label)
    {b total : ℕ} {A : Type} [DecidableEq A] (D : GroupAction b) (pair : P2.PointPair D.Point)
    (shift : D.Group) (hidden : HasHiddenShift D pair shift)
    (wires : Fin (rawTrialQubits b D.pointBits) ↪ Fin total)
    (initial : Density (QWord total)) (fresh : FreshOn wires initial)
    (next : Option D.Group → P2.Program b D.pointBits (1 + outsideWireCount wires) (Option A))
    (hnext : ∀ a, G.Program.OnlyAction (next a)) (hstop : next none = .done none)
    (output : Fin (1 + outsideWireCount wires)) :
    let proc := rawTrialProcedure D pair
    let wire := rawTrialWire b D.pointBits
    let keep := keepWithOutside (P2.oneWire wire) wires
    let law := rawTrialOutputLaw D pair
    let failure := ((law.map Prod.fst) none).toReal
    let failed : PMF (Option D.Group × Density (QWord 1)) := PMF.pure (none, Density.basis (fun _ => false))
    let probability : Set.Icc (0 : ℝ) 1 := ⟨failure, ENNReal.toReal_nonneg,
      by simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (law.map Prod.fst) none)⟩
    let ensemble := (PMF.coin probability).bind fun failed? =>
      if failed? then failed else trialSuccessEnsemble b shift
    let outside := (initial.reindex (splitEquiv wires).symm).discardFirst
    let install := fun state : Density (QWord 1) =>
      ((state.tensor (Density.basis (fun _ => false))).reindex (splitEquiv (P2.oneWire wire))).tensor outside
    PrimitiveCode.recordedState
      (runQubitOutput D .exact ((proc.program.rewire wires).bind fun a => (next a).rewire keep)
        (keep output) initial) =
      PrimitiveCode.recordedState (ensemble.bind fun (a, state) =>
        runQubitOutput D .exact ((next a).rewire keep) (keep output)
          ((install state).reindex (splitEquiv wires))) := by
  classical
  dsimp only
  rw [substituteRawTrial_continuation labelLaw D pair shift hidden wires initial fresh next hnext hstop output]
  congr 2
  funext ⟨a, state⟩
  dsimp only
  rw [runQubitOutput_rewire_exact_marginal, placedMarginal_keepWithOutside]
  congr 3
  unfold GRead.placedMarginal
  rw [GInfra.density_reindex_trans, Equiv.symm_trans_self, GInfra.density_reindex_refl,
    GInfra.density_discardSecond_tensor]

end LevelledHE.Lib.GTransition

end
