module

public import LevelledHE.Defs.G.Procedures

@[expose] public section

namespace LevelledHE.Lib.GInfra

open LevelledHE.G Cslib.Quantum
open LevelledHE.P2 (Density QWord)

variable {b width n : ℕ} {α β : Type}

/-- Sequential composition threads the final state and both records into the continuation. -/
theorem runJointFrom_bind (ideal : Gate (b + width + width)) (schedule : FixedSchedule b width)
    (prog : P2.Program b width n α) (next : α → P2.Program b width n β)
    (ρ : Density (QWord n)) (history record : List Bool) :
    Program.runJointFrom ideal schedule (prog.bind next) ρ history record =
      (Program.runJointFrom ideal schedule prog ρ history record).bind
        (fun (history', record', a, post) =>
          Program.runJointFrom ideal schedule (next a) post history' record') := by
  classical
  induction prog generalizing ρ history record with
  | done a => simp [P2.Program.bind, Program.runJointFrom]
  | gate g valid body ih =>
    simpa only [P2.Program.bind, Program.runJointFrom] using ih _ _ _
  | measure i body ih =>
    simp only [P2.Program.bind, Program.runJointFrom, PMF.bind_bind]
    congr 1
    funext x
    obtain ⟨bit, post⟩ := x
    exact ih bit post _ _
  | primitive code wires body ih =>
    cases code with
    | action =>
      simp only [P2.Program.bind, Program.runJointFrom, PMF.bind_bind]
      congr 1
      funext x
      obtain ⟨outcomes, post⟩ := x
      exact ih Fin.elim0 post _ _
    | fourier =>
      simpa only [P2.Program.bind, Program.runJointFrom] using ih Fin.elim0 _ _ _
    | rotated =>
      simpa only [P2.Program.bind, Program.runJointFrom] using ih (fun _ => false) _ _ _

/-- Prefixing either record before a run is equivalent to prefixing that record afterward. -/
theorem runJointFrom_prefix (ideal : Gate (b + width + width)) (schedule : FixedSchedule b width)
    (prog : P2.Program b width n α) (ρ : Density (QWord n))
    (history record history₀ record₀ : List Bool) :
    Program.runJointFrom ideal schedule prog ρ (history₀ ++ history) (record₀ ++ record) =
      (Program.runJointFrom ideal schedule prog ρ history record).map
        (fun (history', record', a, post) => (history₀ ++ history', record₀ ++ record', a, post)) := by
  classical
  induction prog generalizing ρ history record with
  | done a => simp [Program.runJointFrom]
  | gate g valid body ih =>
    simpa only [Program.runJointFrom] using ih _ _ _
  | measure i body ih =>
    simp only [Program.runJointFrom, PMF.map_bind, List.append_assoc]
    congr 1
    funext x
    obtain ⟨bit, post⟩ := x
    exact ih bit post _ _
  | primitive code wires body ih =>
    cases code with
    | action =>
      simp only [Program.runJointFrom, PMF.map_bind, List.append_assoc]
      congr 1
      funext x
      obtain ⟨outcomes, post⟩ := x
      exact ih Fin.elim0 post _ _
    | fourier =>
      simpa only [Program.runJointFrom] using ih Fin.elim0 _ _ _
    | rotated =>
      simpa only [Program.runJointFrom] using ih (fun _ => false) _ _ _

end LevelledHE.Lib.GInfra
end
