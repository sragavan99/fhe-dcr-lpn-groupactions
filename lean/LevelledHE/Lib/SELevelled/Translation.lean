module

public import LevelledHE.Defs.SE.Levelled
public import CslibFrontier.Computability.Circuit.Depth

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits

private def schemeGateCost : SE.SchemeGate → ℕ
  | .const _ => 0
  | .nand | .ident => 1

private theorem schemeWire_castSucc {m k : ℕ} (w : Wire (m + 2) k) :
    SE.schemeWire w.castSucc = (SE.schemeWire w).castSucc := by
  cases w with
  | input i =>
    by_cases hi : i.val < m <;> simp [SE.schemeWire, Wire.castSucc, hi]
  | gate j => rfl

/-- Replacing the two added input constants by gates of cost zero preserves depth.
The induction is the weighted-depth version of SEClosed's `schemeProgram_trace`. -/
private theorem schemeProgram_depth {m k : ℕ} (p : Program nandSignature (m + 2) k)
    (w : Wire (m + 2) k) :
    (SE.schemeProgram p).wireDepthsWith schemeGateCost (SE.schemeWire w) = p.wireDepths w := by
  induction p with
  | empty =>
    cases w with
    | gate i => exact Fin.elim0 i
    | input i =>
      by_cases hi : i.val < m
      · simp only [SE.schemeWire, dite_eq_left hi, Program.wireDepthsWith_input]
        rfl
      · have hj : i.val - m < 2 := by have := i.isLt; omega
        simp only [SE.schemeWire, dite_eq_right hi]
        let j : Fin 2 := ⟨i.val - m, hj⟩
        change (SE.schemeProgram (Program.empty : Program nandSignature (m + 2) 0)).wireDepthsWith
          schemeGateCost (.gate j) = 0
        exact Fin.lastCases (by rfl) (fun i => Fin.cases (by rfl) (fun j => j.elim0) i) j
  | @gate k p line ih =>
    let line' : Line SE.schemeSignature m (k + 2) :=
      ⟨.nand, fun j => SE.schemeWire (line.wires j)⟩
    have hstep (w : Wire (m + 2) k) :
        ((SE.schemeProgram p).gate line').wireDepthsWith schemeGateCost
          (SE.schemeWire w.castSucc) = (p.gate line).wireDepths w.castSucc := by
      rw [schemeWire_castSucc, Program.wireDepthsWith_gate_castSucc, ← Program.wireDepthsWith_one,
        Program.wireDepthsWith_gate_castSucc, Program.wireDepthsWith_one, ih]
    cases w with
    | input i => exact hstep (.input i)
    | gate g =>
      refine Fin.lastCases ?_ (fun j => hstep (.gate j)) g
      change ((SE.schemeProgram p).gate line').depthsWith schemeGateCost (Fin.last (k + 2)) =
        (p.gate line).depths (Fin.last k)
      rw [Program.depthsWith_gate_last, Program.depths_gate_last]
      change max ((SE.schemeProgram p).wireDepthsWith schemeGateCost (SE.schemeWire (line.wires 0)))
          ((SE.schemeProgram p).wireDepthsWith schemeGateCost (SE.schemeWire (line.wires 1))) + 1 =
        max (p.wireDepths (line.wires 0)) (p.wireDepths (line.wires 1)) + 1
      rw [ih, ih]

private theorem wireDepths_mapInputs {σ : Signature} {m n k : ℕ}
    (p : Program σ m k) (f : Fin m → Fin n) (w : Wire m k) :
    (p.mapInputs f).wireDepths (.mapInputs f w) = p.wireDepths w := by
  cases w with
  | input i => rfl
  | gate g =>
    change (p.mapInputs f).eval (depthInterpretation (fun _ => 1)) (fun _ => 0) g =
      p.eval (depthInterpretation (fun _ => 1)) (fun _ => 0) g
    rw [Program.eval_mapInputs]
    rfl

/-- Compiling a Boolean circuit into the SE basis consumes at most twice its Boolean depth. -/
theorem schemeOfBoolean_depth {m : ℕ} (C : Circuit Boolean.signature m 1) :
    SE.schemeDepth (SE.schemeOfBoolean C) ≤ 2 * C.depth := by
  let D := Lib.FHE.closedCircuit C
  have htrace (w : Wire m (D.size + 2)) :
      (SE.schemeProgram D.program).trace (depthInterpretation schemeGateCost) (fun _ => 0) w =
        (SE.schemeProgram D.program).wireDepthsWith schemeGateCost w := by
    cases w <;> rfl
  change (SE.schemeProgram D.program).trace (depthInterpretation schemeGateCost) (fun _ => 0)
    (SE.schemeWire (D.outputs 0)) ≤ _
  rw [htrace]
  rw [schemeProgram_depth]
  dsimp only [D, Lib.FHE.closedCircuit]
  cases h : Lib.Main.translate C with
  | inl b =>
    change 0 ≤ _
    exact Nat.zero_le _
  | inr sched =>
    change (sched.program.mapInputs (Fin.castAdd 2)).wireDepths
      ((sched.outputs 0).mapInputs (Fin.castAdd 2)) ≤ _
    rw [wireDepths_mapInputs]
    exact (sched.outputDepths_le_depth 0).trans (Lib.Main.translate_depth C sched h)

end LevelledHE.Lib.SELevelled

end
