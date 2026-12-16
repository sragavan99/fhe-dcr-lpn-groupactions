module

public import LevelledHE.Defs.Closed
public import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Control.Monad.MapM

/-! The closed outer evaluation uses one indexed store and visits relevant gates in program order. -/

@[expose] public section

namespace LevelledHE.Lib.FHEEvalScheduleAlt

open Cslib Cslib.Circuits

abbrev ClosedCircuitCode := List (NandOp × List ℕ) × List ℕ

/-- One bundle per input and constant, followed by one slot per gate. -/
def closedInitialBundles (N arity gates : ℕ) (inputs : List (List ℕ)) : List (List ℕ) :=
  (List.range arity).map (fun i => inputs.getD i []) ++
    [[closedConstantLane N false], [closedConstantLane N true]] ++ List.replicate gates []

/-- The two operands of a coded NAND gate. -/
def closedCodeOperands (gates : List (NandOp × List ℕ)) (prev : List (List ℕ)) (g : ℕ) :
    List (List ℕ) :=
  let wires := (gates.getD g (.nand, [])).2
  [prev.getD (wires.getD 0 0) [], prev.getD (wires.getD 1 0) []]

/-- Execute a scheduled gate and store its bundle at its global wire index. -/
noncomputable def closedCodeStep (S : LevelledSetup) (lam : ℕ) (pub : TransitionPublic (S.tp lam))
    (arity count : ℕ) (gates : List (NandOp × List ℕ)) (prev : List (List ℕ)) (g : ℕ) :
    DrawComp (List (List ℕ)) := do
  let B ← S.closedGateBundle lam pub .nand (closedCodeOperands gates prev g) count
  pure (prev.set (arity + 2 + g) B)

/-- Read the circuit's designated output from the numeric wire store. -/
def closedCodeOutput (code : ClosedCircuitCode) (prev : List (List ℕ)) : List ℕ :=
  prev.getD (code.2.getD 0 0) []

/-- The ordinary closed evaluator on supplied gate indices, ending with the delivered identity. -/
noncomputable def closedEvalByCode (S : LevelledSetup) (lam : ℕ) (pub : TransitionPublic (S.tp lam))
    (arity : ℕ) (code : ClosedCircuitCode) (indices : List ℕ) (inputs : List (List ℕ)) :
    DrawComp (List ℕ) := do
  let count := nuL lam (closedLaneIndex (indices.length + 1))
  let prev ← indices.foldlM (closedCodeStep S lam pub arity count code.1)
    (closedInitialBundles pub.N arity code.1.length inputs)
  S.closedGateBundle lam pub .ident [closedCodeOutput code prev] (S.prm lam).nu

private def closedInputWires {arity : ℕ} (N : ℕ) (inputs : List (List ℕ)) :
    Fin (arity + 2) → List ℕ :=
  Fin.append (fun i : Fin arity => inputs.getD i [])
    ![[closedConstantLane N false], [closedConstantLane N true]]

private def closedBundleState {n m : ℕ} (inputs : Fin n → List ℕ) (prev : Fin m → List ℕ) :
    List (List ℕ) :=
  List.ofFn inputs ++ List.ofFn prev

private theorem closedInitialBundles_eq (N arity gates : ℕ) (inputs : List (List ℕ)) :
    closedInitialBundles N arity gates inputs =
      closedBundleState (closedInputWires (arity := arity) N inputs) (fun _ : Fin gates => []) := by
  have hinput : (List.range arity).map (fun i => inputs.getD i []) =
      List.ofFn (fun i : Fin arity => inputs.getD i []) := by
    apply List.ext_getElem (by simp)
    intro j _ _
    simp
  simp only [closedInitialBundles, hinput, closedBundleState, closedInputWires, List.ofFn_const]
  rw [List.ofFn_fin_append]
  rfl

private theorem closedBundleState_getD {n m : ℕ} (inputs : Fin n → List ℕ) (prev : Fin m → List ℕ)
    (w : Wire n m) :
    (closedBundleState inputs prev).getD w.toNat [] =
      match w with
      | .input i => inputs i
      | .gate g => prev g := by
  rw [closedBundleState, Wire.getD_append_toNat]
  cases w <;> rfl

private theorem closedBundleState_set {n m : ℕ} (inputs : Fin n → List ℕ) (prev : Fin m → List ℕ)
    (g : Fin m) (B : List ℕ) :
    (closedBundleState inputs prev).set (n + g) B = closedBundleState inputs (Function.update prev g B) := by
  rw [closedBundleState, closedBundleState, List.set_append_right _ _ (by simp), List.length_ofFn,
    Nat.add_sub_cancel_left, List.set_ofFn]

private noncomputable def closedTypedStep (S : LevelledSetup) (lam : ℕ)
    (pub : TransitionPublic (S.tp lam)) {arity : ℕ} (C : NandCircuit arity 1)
    (inputs : Fin (arity + 2) → List ℕ) (count : ℕ) (prev : Fin C.size → List ℕ) (g : Fin C.size) :
    DrawComp (Fin C.size → List ℕ) := do
  let line := C.program.lines g
  let wireBundle : Wire (arity + 2) C.size → List ℕ
    | .input i => inputs i
    | .gate j => prev j
  let B ← S.closedGateBundle lam pub .nand [wireBundle (line.wires 0), wireBundle (line.wires 1)] count
  pure (Function.update prev g B)

private theorem closedCodeStep_eq (S : LevelledSetup) (lam : ℕ)
    (pub : TransitionPublic (S.tp lam)) {arity : ℕ} (C : NandCircuit arity 1)
    (inputs : Fin (arity + 2) → List ℕ) (count : ℕ) (prev : Fin C.size → List ℕ) (g : Fin C.size) :
    closedCodeStep S lam pub arity count C.code.1 (closedBundleState inputs prev) g =
      closedBundleState inputs <$> closedTypedStep S lam pub C inputs count prev g := by
  have hline : C.code.1.getD g (.nand, []) = (C.program.lines g).code :=
    C.program.getD_code g (.nand, [])
  have hwire (i : Fin 2) : (C.program.lines g).code.2.getD i.val 0 =
      ((C.program.lines g).wires i).toNat := by
    cases hop : (C.program.lines g).op
    simp only [Line.code]
    exact List.getD_ofFn_of_lt _ (by simpa [hop] using i.isLt) 0
  have hzero : (C.program.lines g).code.2.getD 0 0 =
      ((C.program.lines g).wires 0).toNat := hwire 0
  have hone : (C.program.lines g).code.2.getD 1 0 =
      ((C.program.lines g).wires 1).toNat := hwire 1
  simp only [closedCodeStep, closedTypedStep, closedCodeOperands, hline, hzero, hone,
    closedBundleState_getD, closedBundleState_set, map_bind, map_pure]
  generalize (C.program.lines g).wires 0 = w₀
  generalize (C.program.lines g).wires 1 = w₁
  cases w₀ <;> cases w₁ <;> rfl

private theorem closedCodeFold_eq (S : LevelledSetup) (lam : ℕ)
    (pub : TransitionPublic (S.tp lam)) {arity : ℕ} (C : NandCircuit arity 1)
    (inputs : Fin (arity + 2) → List ℕ) (count : ℕ)
    (gs : List (Fin C.size)) (prev : Fin C.size → List ℕ) :
    (gs.map Fin.val).foldlM (closedCodeStep S lam pub arity count C.code.1)
        (closedBundleState inputs prev) =
      closedBundleState inputs <$> gs.foldlM (closedTypedStep S lam pub C inputs count) prev := by
  induction gs generalizing prev with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.foldlM_cons, closedCodeStep_eq, bind_map_left, map_bind, ih]

/-- The coded scheduler agrees with the typed closed evaluator when the supplied gate list is
the program-order list of relevant gates. -/
theorem closedEvalByCode_eq (S : LevelledSetup) (lam : ℕ)
    (pub : TransitionPublic (S.tp lam)) {arity : ℕ} (C : NandCircuit arity 1)
    (indices : List ℕ) (inputs : List (List ℕ)) (hindices : indices = (closedRelevantGates C).map Fin.val) :
    closedEvalByCode S lam pub arity C.code indices inputs =
      S.closedEvalBundles lam pub C (fun i => inputs.getD i []) := by
  subst indices
  simp only [closedEvalByCode, List.length_map]
  rw [show C.code.1.length = C.size from Circuit.length_code_fst C, closedInitialBundles_eq]
  rw [closedCodeFold_eq S lam pub C _ _ (closedRelevantGates C), bind_map_left]
  have hout : C.code.2.getD 0 0 = (C.outputs 0).toNat := by
    change (List.ofFn fun j => (C.outputs j).toNat).getD 0 0 = _
    exact List.getD_ofFn_of_lt _ (show 0 < 1 by decide) 0
  simp only [closedCodeOutput, hout, closedBundleState_getD, closedInputWires,
    LevelledSetup.closedEvalBundles, closedGateCount]
  refine congrArg₂ (fun (computation : DrawComp (Fin C.size → List ℕ))
      (finish : (Fin C.size → List ℕ) → DrawComp (List ℕ)) => computation >>= finish) ?_ ?_
  · apply congrArg (fun step => (closedRelevantGates C).foldlM step (fun _ => []))
    funext prev g
    unfold closedTypedStep
    dsimp only
    generalize (C.program.lines g).wires 0 = w₀
    generalize (C.program.lines g).wires 1 = w₁
    cases w₀ <;> cases w₁ <;> rfl
  · funext prev
    generalize C.outputs 0 = w
    cases w <;> rfl

end LevelledHE.Lib.FHEEvalScheduleAlt

end
