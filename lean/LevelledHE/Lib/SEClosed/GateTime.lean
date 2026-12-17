module

public import LevelledHE.Lib.SEClosed.BundleTime
public import LevelledHE.Lib.SECircuitAlt.ClosedNumericSchedule
public import CslibFrontier.Languages.Probabilistic.Iteration
import LevelledHE.Lib.SEInfraAlt.ReadTiming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.PPT.Capture

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Lib.SECircuitAlt (ClosedNumericGate encClosedNumericGate)
open Cslib.Encoding (length_encProd)

/-- The closed loop retains its input arity and the common internal lane count. -/
abbrev GateContext := ℕ × SE.TransitionData × ℕ × ℕ
abbrev encGateContext : GateContext ↪ List Bool :=
  encProd encUnary (encProd SE.encSETransitionData (encProd encUnary encUnary))

abbrev GateState := List ClosedNumericGate × List (List SE.Pair)
abbrev encGateState : GateState ↪ List Bool := encProd (encList encClosedNumericGate) SE.encPairLists
abbrev encGateArgs : GateContext × GateState ↪ List Bool := encProd encGateContext encGateState

abbrev fallbackGate : ClosedNumericGate := (0, false, [])

def closedWireBundle (store : List (List SE.Pair)) (wire : ℕ) : List SE.Pair :=
  store.getD wire [(1, 1)]

theorem closedWireBundle_polyTime :
    ComputableInPolyTime (fun a : List (List SE.Pair) × ℕ => closedWireBundle a.1 a.2)
      (encProd SE.encPairLists encNat) encBundle :=
  listGetD_binary (encA := encBundle) [(1, 1)] (fst SE.encPairLists encNat) (snd SE.encPairLists encNat)

def closedGateArgs (a : GateContext × GateState) : BundleArgs :=
  let gate := a.2.1.headD fallbackGate
  (a.1.2.2.2, a.1.1, a.1.2.1, gate.2.1, gate.2.2.map (closedWireBundle a.2.2))

private theorem closedGateArgs_polyTime : ComputableInPolyTime closedGateArgs encGateArgs encBundleArgs := by
  let h := id' (encIn := encGateArgs)
  have hgate := (headD (encA := encClosedNumericGate)
    (encL := encList encClosedNumericGate) fallbackGate).comp h.snd'.fst'
  have ho := mapWith closedWireBundle_polyTime h.snd'.snd' hgate.snd'.snd'
  exact h.fst'.snd'.snd'.snd'.prod (h.fst'.fst'.prod (h.fst'.snd'.fst'.prod (hgate.snd'.fst'.prod ho)))

def closedGateCommit (a : GateContext × GateState) (B : List SE.Pair) : GateState :=
  let gate := a.2.1.headD fallbackGate
  (a.2.1.tail, a.2.2.set (a.1.2.2.1 + gate.1) B)

private theorem closedGateCommit_polyTime :
    ComputableInPolyTime (fun a : (GateContext × GateState) × List SE.Pair => closedGateCommit a.1 a.2)
      (encProd encGateArgs encBundle) encGateState := by
  let h := id' (encIn := encProd encGateArgs encBundle)
  have hgate := (headD (encA := encClosedNumericGate)
    (encL := encList encClosedNumericGate) fallbackGate).comp h.fst'.snd'.fst'
  have hTail := tail (encA := encClosedNumericGate)
    (encL := encList encClosedNumericGate) |>.comp h.fst'.snd'.fst'
  have hi := unary_add' h.fst'.fst'.snd'.snd'.fst' hgate.fst'
  exact hTail.prod (listSetWithInput encBundle h.fst'.snd'.snd' hi h.snd')

/-- Run the first live gate from the numeric schedule and replace its wire bundle. -/
noncomputable def closedGateStep (lane : SE.LaneInput → ProbComp SE.Pair) (a : GateContext × GateState) :
    ProbComp GateState :=
  if a.2.1.isEmpty then pure a.2
  else closedGateCommit a <$> closedBundleProgram lane (closedGateArgs a)

private theorem closedGateStep_ppt {lane : SE.LaneInput → ProbComp SE.Pair}
    (hlane : IsPPTOn SE.encSELaneInput SE.encSEPair lane) :
    IsPPTOn encGateArgs encGateState (closedGateStep lane) := by
  let h := snd encGateContext encGateState
  have htest := ((length_list' h.fst').decide_eq' (const 0)).of_enc_eq
    (g := fun a : GateContext × GateState => a.2.1.isEmpty) (fun a => by
      cases a.2.1 <;> rfl)
  have hStep := ((closedBundleProgram_ppt hlane).preprocess closedGateArgs_polyTime).map_with
    (f := closedGateCommit) closedGateCommit_polyTime
  exact IsPPTOn.cond htest h.isPPTOn hStep

private def gateGrowth (a : GateContext) : ℕ := 2 * (a.2.2.2 * (24 * (SE.params a.1).t + 3)) + 1

private theorem gateGrowth_polyTime : ComputableInPolyTime gateGrowth encGateContext encUnary := by
  let h := id' (encIn := encGateContext)
  have ht := SEInfraAlt.readParamsT_unary.comp h.fst'
  have hWidth := unary_add' (unary_mul' (const 24) ht) (const 3)
  exact unary_add' (unary_mul' (const 2) (unary_mul' h.snd'.snd'.snd' hWidth)) (const 1)

private theorem closedGateStep_growth {lane : SE.LaneInput → ProbComp SE.Pair}
    (a : GateContext × GateState) {st : GateState} (hs : st ∈ (closedGateStep lane a).eval.support) :
    (encGateState st).length ≤ (encGateState a.2).length + gateGrowth a.1 := by
  rcases a with ⟨ctx, gates, store⟩
  cases gates with
  | nil =>
    simp only [closedGateStep, List.isEmpty_nil, ite_true, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hs
    subst st
    exact Nat.le_add_right _ _
  | cons g gs =>
    simp only [closedGateStep, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      ProbComp.eval_map, PMF.mem_support_map_iff] at hs
    obtain ⟨B, hB, rfl⟩ := hs
    have hBwidth := closedBundleProgram_length_le hB
    change (encBundle B).length ≤ ctx.2.2.2 * (24 * (SE.params ctx.1).t + 3) at hBwidth
    have hset := length_encList_set_le (enc := encBundle) store (ctx.2.2.1 + g.1) B
    change (SE.encPairLists (store.set (ctx.2.2.1 + g.1) B)).length ≤
      (SE.encPairLists store).length + 2 * (encBundle B).length + 1 at hset
    simp only [closedGateCommit, List.headD_cons, List.tail_cons, encGateState,
      length_encProd, gateGrowth, encList_cons, List.length_append, length_delimit]
    omega

/-- The gate count is the length of the numeric schedule. The per-step wire-store growth
charges only the context's lane width, so the strict clock is polynomial in the initial state. -/
noncomputable def closedGateRun (lane : SE.LaneInput → ProbComp SE.Pair)
    (a : GateContext × GateState) : ProbComp GateState :=
  OracleComp.iterate a.2.1.length (fun state => closedGateStep lane (a.1, state)) a.2

attribute [local irreducible] closedGateStep in
theorem closedGateRun_ppt {lane : SE.LaneInput → ProbComp SE.Pair}
    (hlane : IsPPTOn SE.encSELaneInput SE.encSEPair lane) :
    IsPPTOn encGateArgs encGateState (closedGateRun lane) := by
  let h := id' (encIn := encGateArgs)
  have hStep : IsPPTOn (encProd encGateArgs encGateState) encGateState
      (fun a => closedGateStep lane (a.1.1, a.2)) :=
    (closedGateStep_ppt hlane).preprocess ((fst encGateArgs encGateState).fst'.prod
      (snd encGateArgs encGateState))
  have hGrowth := gateGrowth_polyTime.comp h.fst'
  have hb : PolyBounded (fun a : GateContext × GateState => (encGateArgs a).length)
      (fun a => gateGrowth a.1) := by
    simpa only [encUnary_apply, List.length_replicate, Function.comp_apply] using hGrowth.polyBounded_length
  exact IsPPTOn.iterateWith_of_bounded_growth (step := fun a s => closedGateStep lane (a.1, s))
    (length_list' h.snd'.fst') h.snd' hStep hb (fun a s _ hs => closedGateStep_growth (a.1, s) hs)

end LevelledHE.Lib.SEClosed

end
