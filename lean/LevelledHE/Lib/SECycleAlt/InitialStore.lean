module

public import LevelledHE.Defs.SE.Closed

@[expose] public section

namespace LevelledHE.Lib.SECycleAlt

open Cslib.Circuits

/-- The slot of a constant gate contains its fixed ciphertext. Other gate slots
hold a singleton until the evaluator writes the computed bundle. -/
def closedInitialGateBundle (N : ℕ) : SE.SchemeGate → List SE.Pair
  | .const b => [SE.constantPair N b]
  | .nand | .ident => [(1, 1)]

/-- Initialize the closed evaluator's store in numeric wire order. The input slots
use the same normalization as `SE.closedEvalAt`. -/
def closedInitialStore (lam N : ℕ) (C : Σ m, SE.SchemeCircuit m) (cs : List (List Bool)) :
    List (List SE.Pair) :=
  let p := SE.params lam
  ((List.range C.1).map fun i => SE.closedInputBundle p.t p.nu N (cs.getD i [])) ++
    (C.2.code.1.map fun line => closedInitialGateBundle N line.1)

@[simp]
theorem closedInitialStore_length (lam N : ℕ) (C : Σ m, SE.SchemeCircuit m) (cs : List (List Bool)) :
    (closedInitialStore lam N C cs).length = C.1 + C.2.size := by
  simp only [closedInitialStore, List.length_append, List.length_map, List.length_range]
  exact congrArg (C.1 + ·) (Circuit.length_code_fst C.2)

/-- The numeric wire lookup agrees with the evaluator's input and constant branches.
It also returns the initial placeholder for a nonconstant gate. -/
theorem closedInitialStore_getD_wire (lam N : ℕ) (C : Σ m, SE.SchemeCircuit m) (cs : List (List Bool))
    (w : Wire C.1 C.2.size) :
    (closedInitialStore lam N C cs).getD w.toNat [(1, 1)] =
      match w with
      | .input i => SE.closedInputBundle (SE.params lam).t (SE.params lam).nu N (cs.getD i [])
      | .gate i => closedInitialGateBundle N (C.2.program.lines i).op := by
  rw [List.getD_eq_getElem _ _ (by simpa only [closedInitialStore_length] using w.toNat_lt)]
  cases w with
  | input i =>
    simp only [closedInitialStore, Wire.toNat_input]
    rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact i.isLt)]
    simp only [List.getElem_map, List.getElem_range]
  | gate i =>
    simp only [closedInitialStore, Wire.toNat_gate]
    rw [List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem_map]
    have h := C.2.program.getD_code i (.nand, [])
    have hi : i.val < C.2.program.code.length := by
      rw [Program.length_code C.2.program]
      exact i.isLt
    rw [List.getD_eq_getElem _ _ hi] at h
    exact congrArg (fun line => closedInitialGateBundle N line.1) h

theorem closedInitialStore_getD_input (lam N : ℕ) (C : Σ m, SE.SchemeCircuit m) (cs : List (List Bool))
    (i : Fin C.1) :
    (closedInitialStore lam N C cs).getD i.val [(1, 1)] =
      SE.closedInputBundle (SE.params lam).t (SE.params lam).nu N (cs.getD i []) :=
  closedInitialStore_getD_wire lam N C cs (.input i)

theorem closedInitialStore_getD_const (lam N : ℕ) (C : Σ m, SE.SchemeCircuit m) (cs : List (List Bool))
    (i : Fin C.2.size) {b : Bool} (h : (C.2.program.lines i).op = .const b) :
    (closedInitialStore lam N C cs).getD (C.1 + i.val) [(1, 1)] = [SE.constantPair N b] := by
  have hi := closedInitialStore_getD_wire lam N C cs (.gate i)
  simpa only [Wire.toNat_gate, h, closedInitialGateBundle] using hi

end LevelledHE.Lib.SECycleAlt

end
