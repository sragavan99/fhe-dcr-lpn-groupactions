module

public import LevelledHE.Defs.SE.SchemeCircuit

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Circuits

private theorem schemeWire_castSucc {m k : ℕ} (w : Wire (m + 2) k) :
    SE.schemeWire w.castSucc = (SE.schemeWire w).castSucc := by
  cases w with
  | input i =>
    by_cases hi : i.val < m <;> simp [SE.schemeWire, Wire.castSucc, hi]
  | gate j => rfl

private theorem schemeProgram_empty_trace {m : ℕ} (x : Fin m → Bool) (i : Fin (m + 2)) :
    (SE.schemeProgram (Program.empty : Program nandSignature (m + 2) 0)).trace
      SE.schemeInterpretation x (SE.schemeWire (.input i)) = Fin.append x ![false, true] i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    simp only [SE.schemeWire, Fin.val_castAdd, dite_eq_left j.isLt, Program.trace_input]
  · rw [Fin.append_right]
    have hgate : SE.schemeWire (Wire.input (Fin.natAdd m j) : Wire (m + 2) 0) =
        Wire.gate j := by
      have hj : ¬ (Fin.natAdd m j).val < m := by
        simp only [Fin.val_natAdd]
        omega
      rw [SE.schemeWire, dite_eq_right hj]
      congr
      simp
    rw [hgate]
    fin_cases j <;> rfl

/-- The SE representation of the two NAND constant inputs as leading gates preserves every
wire value. -/
theorem schemeProgram_trace {m k : ℕ} (p : Program nandSignature (m + 2) k)
    (x : Fin m → Bool) (w : Wire (m + 2) k) :
    (SE.schemeProgram p).trace SE.schemeInterpretation x (SE.schemeWire w) =
      p.trace nandInterpretation (Fin.append x ![false, true]) w := by
  induction p with
  | empty =>
    cases w with
    | input i => exact schemeProgram_empty_trace x i
    | gate i => exact Fin.elim0 i
  | @gate k p line ih =>
    let line' : Line SE.schemeSignature m (k + 2) :=
      ⟨.nand, fun i => SE.schemeWire (line.wires i)⟩
    have hstep :
        ∀ w : Wire (m + 2) k,
          ((SE.schemeProgram p).gate line').trace SE.schemeInterpretation x (SE.schemeWire w.castSucc) =
            (p.gate line).trace nandInterpretation (Fin.append x ![false, true]) w.castSucc := by
      intro u
      rw [schemeWire_castSucc, Program.trace_gate_castSucc, Program.trace_gate_castSucc, ih]
    cases w with
    | input i => exact hstep (.input i)
    | gate g =>
      refine Fin.lastCases ?_ (fun j => hstep (.gate j)) g
      have hlast : SE.schemeWire (Wire.gate (Fin.last k) : Wire (m + 2) (k + 1)) =
          Wire.gate (Fin.last (k + 2)) := rfl
      change ((SE.schemeProgram p).gate line').trace SE.schemeInterpretation x
          (SE.schemeWire (.gate (Fin.last k))) =
        (p.gate line).trace nandInterpretation (Fin.append x ![false, true]) (.gate (Fin.last k))
      rw [hlast]
      change ((SE.schemeProgram p).gate line').eval SE.schemeInterpretation x (Fin.last (k + 2)) =
        (p.gate line).eval nandInterpretation (Fin.append x ![false, true]) (Fin.last k)
      rw [Program.eval_gate_last, Program.eval_gate_last]
      change (!((SE.schemeProgram p).trace SE.schemeInterpretation x (SE.schemeWire (line.wires 0)) &&
        (SE.schemeProgram p).trace SE.schemeInterpretation x (SE.schemeWire (line.wires 1)))) =
        !(p.trace nandInterpretation (Fin.append x ![false, true]) (line.wires 0) &&
          p.trace nandInterpretation (Fin.append x ![false, true]) (line.wires 1))
      rw [ih, ih]

/-- The Boolean wrapper evaluates the exact original Boolean circuit, following
Part I's `Lib.FHE.closedCircuit_eval` and then replacing the constant inputs. -/
theorem schemeOfBoolean_eval {m : ℕ} (C : Circuit Boolean.signature m 1) (x : Fin m → Bool) :
    (SE.schemeOfBoolean C).eval SE.schemeInterpretation x 0 = C.eval Boolean.interpretation x 0 := by
  let D := Lib.FHE.closedCircuit C
  change (SE.schemeProgram D.program).trace SE.schemeInterpretation x (SE.schemeWire (D.outputs 0)) =
    C.eval Boolean.interpretation x 0
  rw [schemeProgram_trace]
  exact Lib.FHE.closedCircuit_eval C x

/-- Replacing the two constant inputs adds precisely two gates after Part I's Boolean compiler. -/
theorem schemeOfBoolean_size {m : ℕ} (C : Circuit Boolean.signature m 1) :
    (SE.schemeOfBoolean C).size ≤ 3 * C.size + 2 :=
  Nat.add_le_add_right (Lib.FHE.closedCircuit_size C) 2

end LevelledHE.Lib.SEClosed

end
