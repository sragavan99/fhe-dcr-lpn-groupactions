module

public import LevelledHE.Statements.lem_g_hybrid
public import LevelledHE.Proofs.lem_g_params
public import LevelledHE.Lib.GSecurity.DDHSimulation
public import LevelledHE.Lib.GSecurity.Compile

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Filter LevelledHE.G
open LevelledHE.Lib.GSecurity LevelledHE.Lib.GInfraAlt
open LevelledHE.P2 (QuantumTest)
open scoped ENNReal

private theorem levelledDDHSimulation_acceptance (F : ActionFamily) (p : Params) (L : ℕ)
    (bit : Bool) (step : LevelledHybridStep L p.dictionaryList.length)
    (A B : QuantumTest) (hwidth : B.inputQubits = ddhInputWidth F p.b)
    (hrun : ∀ input : List Bool, input.length = B.inputQubits →
      F.ValidWord p.b (input.take (F.descriptionBits p.b)) →
      B.run input = (levelledDDHSimulation F p L step bit input).bind
        (fun word => A.run (QuantumTest.padInput A.inputQubits word)))
    (D : GroupAction p.b) (hD : F.ValidDescription D)
    (tuples : PMF (DDHTuple D)) (hybrid : PMF (List Bool))
    (hclose : CloseTo
      ((tuples.map (encodeDDHTuple D)).bind (levelledDDHSimulation F p L step bit))
      hybrid (ENNReal.ofReal (levelledSamplingError p L))) :
    |Pr[(tuples.map (encodeDDHTuple D)).bind B.run] - P2.levelledAcceptance .framed A hybrid|
      ≤ levelledSamplingError p L := by
  have hgame : (tuples.map (encodeDDHTuple D)).bind B.run =
      framedGame A ((tuples.map (encodeDDHTuple D)).bind (levelledDDHSimulation F p L step bit)) := by
    rw [framedGame_bind, PMF.bind_map, PMF.bind_map]
    apply congrArg tuples.bind
    funext t
    apply hrun
    · rw [encodeDDHTuple_length F D hD t, hwidth]
    · rw [encodeDDHTuple_take_description F D hD t]
      exact (F.descriptionSupport p.b D.pp).2 ⟨D, hD⟩
  rw [hgame]
  exact advantage_framedGame_le_of_closeTo A (samplingError_nonneg p L) hclose

theorem lem_g_hybrid : Statements.lem_g_hybrid := by
  intro F depths hd
  obtain ⟨overhead, hcompile⟩ := compile_levelledDDHSimulation F depths hd
  refine ⟨overhead, ?_⟩
  filter_upwards [hcompile, lem_g_params.2.2.2.2.2.2 F] with lam hcompiler hF
  dsimp only at hcompiler ⊢
  intro bit step A hfit
  obtain ⟨B, hwidth, hsize, honce, hrun⟩ := hcompiler bit step A hfit
  refine ⟨B, hwidth, hsize, honce, hrun, fun D hD => ⟨?_, ?_⟩⟩
  · rw [← ddhTupleReal_map_encode D]
    apply levelledDDHSimulation_acceptance F _ _ bit step A B hwidth hrun D hD
    rw [ddhTupleReal_map_encode D]
    exact closeTo_ddhRealSimulation F _ _ D hD (hF.2.1 D hD) step bit
      (lem_g_params.1 lam).2.2.2.2
  · rw [← ddhTupleRandom_map_encode D]
    apply levelledDDHSimulation_acceptance F _ _ bit step A B hwidth hrun D hD
    rw [ddhTupleRandom_map_encode D]
    exact closeTo_ddhRandomSimulation F _ _ D hD (hF.2.1 D hD) step bit
      (lem_g_params.1 lam).2.2.2.2

end LevelledHE

end
