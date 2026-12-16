module

public import LevelledHE.Defs.Closed
public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTime
import LevelledHE.Lib.EfficiencyAlt.EvalScheduleAgreement
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Circuit.Depth

/-! Recover the live NAND gates from the existing ordered levelization schedule, returning
them in original program order. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open Lib.EfficiencyAlt

def usesNand (rows : List (List ScheduledNode)) (wire : ℕ) : Bool :=
  rows.any fun row => ((row.getD wire none).getD (false, [])).1

/-- The indices of the gates reaching the output, in increasing program order. -/
def closedGateIndices (C : EvalCircuit) : List ℕ :=
  let rows := evalSchedule (C.2.size, C)
  (List.range C.2.size).filter fun g => usesNand rows (C.1 + g)

private theorem useNand_polyTime :
    ComputableInPolyTime (fun a : List (List ScheduledNode) × ℕ => usesNand a.1 a.2)
      (encProd encEvalSchedule encUnary) encBool := by
  let erow := encList encScheduledNode
  let ei := encProd encEvalSchedule encUnary
  have hrow := snd ei erow
  have hw := (snd encEvalSchedule encUnary).comp (fst ei erow)
  have hnode := listGetDWithInput hrow hw none
  have hbool := (optionGetDWithInput hnode (const (false, []))).fst'
  exact anyWithInput (fst encEvalSchedule encUnary) hbool

/-- The scheduler's list of closed gates is polynomial-time computable. -/
theorem closedGateIndices_polyTime :
    ComputableInPolyTime closedGateIndices encNandCircuit (encList encUnary) := by
  let ei := encNandCircuit
  have hraw : ComputableInPolyTime (fun C : EvalCircuit => (C.1, C.2.code))
      ei (encProd encUnary (Circuit.encCode encNandOp)) := of_eq fun _ => rfl
  have hsize : ComputableInPolyTime (fun C : EvalCircuit => C.2.size) ei encUnary :=
    (length_list' hraw.snd'.fst').of_enc_eq fun C => congrArg encUnary C.2.length_code_fst.symm
  have hrows := evalSchedule_polytime.comp (hsize.prod id')
  have htest : ComputableInPolyTime (fun a : EvalCircuit × ℕ =>
      usesNand (evalSchedule (a.1.2.size, a.1)) (a.1.1 + a.2)) (encProd ei encUnary) encBool :=
    useNand_polyTime.comp ((hrows.comp (fst ei encUnary)).prod
      (unary_add' (hraw.fst'.comp (fst ei encUnary)) (snd ei encUnary)))
  exact filterWithInput (range.comp hsize) htest

private theorem useNand_on_gate {n : ℕ} (C : Circuit nandSignature n 1) (g : Fin C.size) :
    usesNand (evalSchedule (C.size, ⟨n, C⟩)) (n + g.val) = true ↔ Kept C (.gate g) := by
  classical
  let w : Wire n C.size := .gate g
  let rows := evalSchedule (C.size, (⟨n, C⟩ : EvalCircuit))
  change usesNand rows w.toNat = true ↔ _
  have hlen : rows.length = C.size := by simp [rows, evalSchedule]
  have hnode (k : ℕ) (hk : k < C.size) :
      (rows.getD k []).getD w.toNat none =
        if IsNode C C.size w (k + 1) then
          some ((match nodeType C w (k + 1) with | .nand => true | .ident => false),
            (operandWires C w (k + 1)).map Wire.toNat)
        else none := by
    dsimp only [rows]
    rw [evalSchedule_getD C _ _ hk, scheduleRow_getD, scheduledNode_eq]
    rfl
  rw [usesNand, List.any_eq_true]
  constructor
  · rintro ⟨row, hr, hw⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [← List.getD_eq_getElem rows [] hk, hnode k (by simpa only [hlen] using hk)] at hw
    split at hw
    · rename_i h
      exact h.2.1.resolve_left (by simp [w])
    · cases hw
  · intro h
    let k := layerOf C w
    have hkpos : 0 < k := C.program.depths_pos g
    have hkle : k ≤ C.size :=
      (C.program.wireDepths_le_depth w).trans C.program.depth_le_gateCount
    have hk : k - 1 < rows.length := by omega
    have he : k - 1 + 1 = k := by omega
    refine ⟨rows.getD (k - 1) [], by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk, ?_⟩
    rw [hnode _ (by simpa only [hlen] using hk), he]
    have hactive : IsNode C C.size w k := ⟨hkle, Or.inr h, Or.inl rfl⟩
    simp only [hactive, ite_true, Option.getD_some]
    have ht : nodeType C w k = .nand := by simp [w, nodeType, k]
    simp only [ht]

/-- The numeric scheduler retains exactly the frozen closed evaluator's gates and order. -/
theorem closedGateIndices_eq {m : ℕ} (C : NandCircuit m 1) :
    closedGateIndices ⟨m + 2, C⟩ = (closedRelevantGates C).map Fin.val := by
  classical
  unfold closedGateIndices closedRelevantGates
  change (List.range C.size).filter _ = ((List.finRange C.size).filter _).map Fin.val
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  apply List.filter_congr
  intro g _
  apply Bool.eq_iff_iff.mpr
  simpa only [Function.comp_apply, decide_eq_true_eq] using useNand_on_gate C g

end LevelledHE.Lib.FHE

end
