module

public import LevelledHE.Lib.SEClosed.GateTime
public import LevelledHE.Lib.SEPairsAlt.ClosedStoreLaw
import LevelledHE.Lib.SEPairsAlt.ClosedNormalization
import LevelledHE.Lib.SELevelled.Distribution
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.SEPairsAlt

open Cslib Cslib.Circuits Cslib.Probability
open Lib.SEClosed Lib.SECircuitAlt Lib.SECycleAlt
open Lib.SELevelled (eval_draw_bind eval_draw_pure)

private def entryIsNand : NodeType → Bool
  | .nand => true
  | .ident => false

private def encodeScheduleEntry {m : ℕ} {C : SE.SchemeCircuit m}
    (a : ClosedScheduleEntry C) : ClosedNumericGate :=
  (a.1.val, entryIsNand a.2.1, a.2.2.map Wire.toNat)

private theorem entryIsNand_decode (ty : NodeType) :
    (if entryIsNand ty then NodeType.nand else .ident) = ty := by
  cases ty <;> rfl

attribute [local irreducible] SE.params SE.closedGateBundle

/-- The numeric store loop and the typed fold use the same bundle law at each gate.
After the last commit, the numeric output lookup also supplies the frozen identity gate. -/
theorem closedGateRun_bundle_law {lane : SE.LaneInput → ProbComp SE.Pair}
    (hLane : ∀ a ∈ SE.LaneInvocationSupported, (lane a).eval = (SE.laneComputation a).eval)
    {lam : ℕ} (ht : SE.SetupTests lam) {evk : List Bool} {d : SE.TransitionData}
    (hread : SE.readClosedEvaluationKey (SE.params lam).toTransitionParams (SE.params lam).J evk = some d)
    {m : ℕ} (C : SE.SchemeCircuit m) (cs : List (List Bool)) :
    let p := SE.params lam
    let schedule := closedNumericSchedule ⟨m, C⟩
    let count := nuL lam (closedLaneIndex (schedule.length + 1))
    (do
      let (_, store) ← closedGateRun lane ((lam, d, m, count), schedule,
        closedInitialStore lam d.N ⟨m, C⟩ cs)
      closedBundleProgram lane (p.nu, lam, d, false, [closedWireBundle store (C.outputs 0).toNat])
      : ProbComp (List SE.Pair)).eval =
    (SE.closedEvalBundles lam p (d.toPublic p.toTransitionParams) C
      (fun i => SE.closedInputBundle p.t p.nu d.N (cs.getD i []))).run.eval := by
  let p := SE.params lam
  let pub := d.toPublic p.toTransitionParams
  let schedule := SE.closedSchedule C
  let count := nuL lam (closedLaneIndex (schedule.length + 1))
  let ctx : GateContext := (lam, d, m, count)
  let input (i : Fin m) := SE.closedInputBundle p.t p.nu d.N (cs.getD i [])
  let atWire := closedTypedWire C d.N input
  let step (prev : Fin C.size → List SE.Pair) (e : ClosedScheduleEntry C) : SE.DrawComp (Fin C.size → List SE.Pair) := do
    let B ← SE.closedGateBundle p pub (SE.derivedInputs pub) e.2.1 (e.2.2.map (atWire prev)) count
    pure (Function.update prev e.1 B)
  let finishTyped (prev : Fin C.size → List SE.Pair) : PMF (List SE.Pair) :=
    (SE.closedGateBundle p pub (SE.derivedInputs pub) .ident [atWire prev (C.outputs 0)] p.nu).run.eval
  let finishNumeric (st : GateState) : PMF (List SE.Pair) :=
    (closedBundleProgram lane (p.nu, lam, d, false, [closedWireBundle st.2 (C.outputs 0).toNat])).eval
  have hN := (readClosedEvaluationKey_normalized ht hread).1
  have hPower : ∃ k, count = 2 ^ k := ⟨_, rfl⟩
  have hLoop (todo done : List (ClosedScheduleEntry C)) (hSchedule : done ++ todo = schedule)
      (store : List (List SE.Pair)) (prev : Fin C.size → List SE.Pair)
      (hStore : ClosedStoreMatches C d.N input done store prev) :
      (closedGateRun lane (ctx, todo.map encodeScheduleEntry, store)).eval.bind finishNumeric =
        (todo.foldlM step prev).run.eval.bind finishTyped := by
    induction todo generalizing done store prev with
    | nil =>
      simp only [List.map_nil, closedGateRun, List.length_nil, OracleComp.iterate_zero,
        ProbComp.eval_pure, PMF.pure_bind, List.foldlM_nil, eval_draw_pure]
      have hout : closedWireBundle store (C.outputs 0).toNat = atWire prev (C.outputs 0) :=
        hStore.lookup _ fun g hg hc => by
          rw [List.append_nil] at hSchedule
          rw [hSchedule]
          exact closedSchedule_output_mem C hg hc
      have hReady : ∀ B ∈ [closedWireBundle store (C.outputs 0).toNat], ClosedOperandReady d.N B :=
        fun B hB => (List.mem_singleton.mp hB).symm ▸ hStore.ready (C.outputs 0)
      have hargs := closedLaneInput_supported ht hread false
        [closedWireBundle store (C.outputs 0).toNat] rfl hReady
      change (closedBundleProgram lane (p.nu, lam, d, false,
        [closedWireBundle store (C.outputs 0).toNat])).eval = finishTyped prev
      rw [closedBundleProgram_law hLane hargs, hout]
      rfl
    | cons e todo ih =>
      have hp : done ++ [e] <+: SE.closedSchedule C := ⟨todo, by
        simpa only [List.append_assoc, List.singleton_append] using hSchedule⟩
      have he : e ∈ SE.closedSchedule C :=
        hp.sublist.subset (List.mem_append_right done List.mem_cons_self)
      let operands := e.2.2.map (atWire prev)
      have hOperands : (e.2.2.map Wire.toNat).map (closedWireBundle store) = operands := by
        rw [List.map_map]
        apply List.map_congr_left
        intro w hw
        exact hStore.lookup w fun g hg hc => closedSchedule_operand_mem_prefix C hp (hg ▸ hw) hc
      have hReady : ∀ B ∈ operands, ClosedOperandReady d.N B := by
        intro B hB
        rw [← hOperands, List.map_map] at hB
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hB
        exact hStore.ready w
      have hLen : operands.length = (if entryIsNand e.2.1 then 2 else 1) := by
        have h := (closedSchedule_gate_value C (fun _ => false) he).1
        rw [List.length_map]
        cases hty : e.2.1 <;> simpa [hty, entryIsNand] using h
      have hargs := closedLaneInput_supported ht hread (entryIsNand e.2.1) operands hLen hReady
      let bundleLaw := (SE.closedGateBundle p pub (SE.derivedInputs pub) e.2.1 operands count).run.eval
      have hdraw : (closedBundleProgram lane (count, lam, d, entryIsNand e.2.1, operands)).eval =
          bundleLaw := by
        rw [closedBundleProgram_law hLane hargs, entryIsNand_decode]
      have hNumeric :
          (closedGateRun lane (ctx, (e :: todo).map encodeScheduleEntry, store)).eval.bind finishNumeric =
          bundleLaw.bind (fun B =>
            (closedGateRun lane (ctx, todo.map encodeScheduleEntry, store.set (m + e.1.val) B)).eval.bind
              finishNumeric) := by
        simp only [closedGateRun, List.map_cons, List.length_cons, OracleComp.iterate_succ_bind,
          ProbComp.eval_bind, closedGateStep, List.isEmpty_cons, Bool.false_eq_true, ite_false,
          ProbComp.eval_map, PMF.bind_map, closedGateArgs, List.headD_cons, encodeScheduleEntry, ctx]
        rw [hOperands, hdraw]
        rw [PMF.bind_bind]
        rfl
      have hTyped :
          ((e :: todo).foldlM step prev).run.eval.bind finishTyped =
          bundleLaw.bind (fun B => (todo.foldlM step (Function.update prev e.1 B)).run.eval.bind
            finishTyped) := by
        simp only [List.foldlM_cons, step, eval_draw_bind, eval_draw_pure, PMF.bind_bind, PMF.pure_bind]
        rfl
      rw [hNumeric, hTyped]
      apply PMF.bind_congr_on_support
      intro B hB
      have hReadyB : ClosedOperandReady d.N B :=
        closedGateBundle_operandReady (lam := lam) ht d hN e.2.1 operands (count := count) hPower (B := B) hB
      exact ih (done ++ [e]) (by simpa only [List.append_assoc, List.singleton_append] using hSchedule)
        (store.set (m + e.1.val) B) (Function.update prev e.1 B)
        (hStore.commit he hReadyB)
  dsimp only
  rw [closedNumericSchedule_eq, List.length_map]
  change (closedGateRun lane (ctx, schedule.map encodeScheduleEntry,
    closedInitialStore lam d.N ⟨m, C⟩ cs) >>= _).eval = _
  rw [ProbComp.eval_bind]
  change (closedGateRun lane (ctx, schedule.map encodeScheduleEntry,
    closedInitialStore lam d.N ⟨m, C⟩ cs)).eval.bind finishNumeric = _
  rw [hLoop schedule [] rfl _ _ (closedInitialStore_matches ht hN C cs)]
  rw [SE.closedEvalBundles, eval_draw_bind]
  rfl

end LevelledHE.Lib.SEPairsAlt

end
