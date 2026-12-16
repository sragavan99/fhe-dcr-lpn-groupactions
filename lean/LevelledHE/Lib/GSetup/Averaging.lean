module

public import LevelledHE.Defs.G.DDH
public import LevelledHE.Lib.GSecurity.Transfer

@[expose] public section

namespace LevelledHE.Lib.GSetup

open G Cslib.Crypto
open P2 (QuantumTest)

/-- Pointwise DDH bounds on successful descriptions average to the sampled DDH bound. -/
theorem ddhAssumption_of_pointwise (F : ActionFamily) (εA : ℝ) (h : PointwiseDDH F εA) :
    DDHAssumption F εA := by
  refine ⟨h.1, h.2.mono ?_⟩
  intro b hb
  refine ⟨hb.1, fun A hwidth hsize => ?_⟩
  let E : ℝ := (2 : ℝ) ^ (-ddhExponent b εA)
  have hE : 0 ≤ E := by positivity
  unfold QuantumTest.advantage ddhReal ddhRandom
  rw [PMF.bind_bind, PMF.bind_bind]
  apply le_trans (NNReal.coe_le_coe.mpr (Game.advantage_bind_le_of_support _ _ _
    (ε := Real.toNNReal E) ?_)) (Real.coe_toNNReal _ hE).le
  intro o ho
  obtain ⟨D, rfl, hD⟩ := Lib.GSecurity.conditionedSetup_support F hb.1 ho
  simp only [Option.bind_some, show F.description b D.pp = some D from hD]
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ hE]
  exact hb.2 D hD A hwidth hsize

end LevelledHE.Lib.GSetup
end
