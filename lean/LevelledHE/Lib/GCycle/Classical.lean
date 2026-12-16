module

public import LevelledHE.Lib.GCycle.Prefix
public import CslibFrontier.Computability.Circuit.Quantum.Reversible.Sampling.Resources

@[expose] public section

namespace LevelledHE.Lib.GCycle

open G P2 Cslib Cslib.Probability Cslib.Quantum
open Cslib.Quantum.GateCode

def classicalCodeGate (g : GateCode) : ReversibleGate :=
  match g.controls with
  | [] => .flip g.target
  | [a] => .cnot a g.target
  | a :: b :: _ => .toffoli a b g.target

theorem classicalCodeGate_valid {n : ℕ} {g : GateCode} (h : g.isHadamard = false)
    (valid : g.WellFormed n) : (classicalCodeGate g).WellFormed n := by
  obtain ⟨_, t, cs⟩ := g
  subst h
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;>
    simp [GateCode.WellFormed, classicalCodeGate, ReversibleGate.WellFormed] at valid ⊢ <;>
    grind

private theorem classicalCodeGate_apply {n : ℕ} {g : GateCode} (h : g.isHadamard = false)
    (valid : g.WellFormed n) (x : QWord n) :
    (classicalCodeGate g).apply x = g.classicalStep x := by
  obtain ⟨_, t, cs⟩ := g
  subst h
  have ht := valid.2.2 t (by simp)
  funext i
  have hstep := GateCode.readBit_classicalStep (⟨false, t, cs⟩ : GateCode) x i.val
  rw [readBit_of_lt _ i.isLt, readBit_of_lt x i.isLt] at hstep
  rw [hstep]
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · by_cases hi : i.val = t
    · have hi' : (⟨t, ht⟩ : Fin n) = i := Fin.ext hi.symm
      simp [classicalCodeGate, ReversibleGate.apply, ht, hi, hi']
    · simp [classicalCodeGate, ReversibleGate.apply, hi]
  · have ha := valid.2.2 a (by simp)
    by_cases hi : i.val = t
    · have hi' : (⟨t, ht⟩ : Fin n) = i := Fin.ext hi.symm
      simp [classicalCodeGate, ReversibleGate.apply, readBit, ht, ha, hi, hi']
    · simp [classicalCodeGate, ReversibleGate.apply, hi]
  · have ha := valid.2.2 a (by simp)
    have hb := valid.2.2 b (by simp)
    by_cases hi : i.val = t
    · have hi' : (⟨t, ht⟩ : Fin n) = i := Fin.ext hi.symm
      simp [classicalCodeGate, ReversibleGate.apply, readBit, ht, ha, hb, hi, hi']
    · simp [classicalCodeGate, ReversibleGate.apply, hi]
  · have := valid.1
    simp at this

/-- Translate the classical gate list into exact elementary-gate decompositions. -/
def classicalOps {n : ℕ} : (gs : List GateCode) → IsClassical n gs → List (BoundedElementaryOp n)
  | [], _ => []
  | g :: gs, valid =>
    let head := IsClassical.cons.mp valid |>.1
    paperOps (Lib.GSetup.expandedGate (classicalCodeGate g) (classicalCodeGate_valid head.1 head.2))
      ++ classicalOps gs (IsClassical.cons.mp valid).2

private theorem expandedGate_length_le {n : ℕ} (g : ReversibleGate) (valid : g.WellFormed n) :
    (Lib.GSetup.expandedGate g valid).length ≤ 34 := by
  cases g <;> norm_num [Lib.GSetup.expandedGate, ReversibleGate.expand]

theorem classicalOps_length_le {n : ℕ} (gs : List GateCode) (valid : IsClassical n gs) :
    (classicalOps gs valid).length ≤ 34 * gs.length := by
  induction gs with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
    have h := IsClassical.cons.mp valid
    have hsize := expandedGate_length_le (classicalCodeGate g) (classicalCodeGate_valid h.1.1 h.1.2)
    have hrest := ih h.2
    simp only [classicalOps, List.length_append, paperOps, List.length_map, List.length_cons]
    omega

theorem runUnconditional_classicalOps {n : ℕ} (gs : List GateCode)
    (valid : IsClassical n gs) (history : List (Option Bool)) (x : QWord n) :
    runUnconditional (classicalOps gs valid) (PMF.pure (history, Density.basis (x, ()))) =
      PMF.pure (history ++ List.replicate (classicalOps gs valid).length none,
        Density.basis (classicalRun gs x, ())) := by
  induction gs generalizing x history with
  | nil => simp [classicalOps, classicalRun, runUnconditional]
  | cons g gs ih =>
    have h := IsClassical.cons.mp valid
    rw [classicalOps, runUnconditional_append, runUnconditional_reversible, ih,
      classicalCodeGate_apply h.1.1 h.1.2]
    simp only [List.length_append, paperOps, List.length_map, List.replicate_add,
      List.append_assoc, classicalRun_cons]

end LevelledHE.Lib.GCycle

end
