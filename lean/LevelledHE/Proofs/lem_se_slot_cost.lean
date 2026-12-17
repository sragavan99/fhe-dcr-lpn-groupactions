module

public import LevelledHE.Statements.lem_se_slot_cost
public import LevelledHE.Lib.SEInfraAlt.ReadDrawn
public import LevelledHE.Lib.SEInfraAlt.DecPolyDrawn
public import LevelledHE.Lib.SEInfraAlt.SlotDrawn
import LevelledHE.Lib.Efficiency.Timing

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Encoding Turing.MultiTapeTM SE
open Lib.Efficiency

theorem lem_se_slot_cost : Statements.lem_se_slot_cost := by
  obtain ⟨a, ha⟩ := Lib.SEInfraAlt.readComputation_timed
  obtain ⟨b, hb⟩ := Lib.SEInfraAlt.decPolyComputation_timed
  obtain ⟨c, hc⟩ := Lib.SEInfraAlt.slotComputation_timed
  obtain ⟨d, hd⟩ := Lib.SEInfraAlt.readDrawn_timed
  obtain ⟨e, he⟩ := Lib.SEInfraAlt.decPolyDrawn_timed
  obtain ⟨f, hf⟩ := Lib.SEInfraAlt.slotDrawn_timed
  refine ⟨a + b + c + d + e + f, detTimedOn_mono ha ?_, detTimedOn_mono hb ?_,
    detTimedOn_mono hc ?_, timedOn_mono hd ?_, timedOn_mono he ?_, timedOn_mono hf ?_⟩ <;>
    (intro _ _; simp only [Polynomial.eval_add]; omega)

end LevelledHE

end
