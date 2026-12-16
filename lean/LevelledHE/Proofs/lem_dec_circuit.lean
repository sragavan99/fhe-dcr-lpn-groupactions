module

public import LevelledHE.Statements.lem_dec_circuit
public import LevelledHE.Lib.DecCircuit.Correctness
public import LevelledHE.Lib.DecCircuit.PolyTime
public import LevelledHE.Proofs.lem_decoder
public import LevelledHE.Proofs.lem_levelize
public import LevelledHE.Proofs.lem_majority
public import LevelledHE.Proofs.lem_paillier

/-! The decryption circuit and its uniform lane generators. -/

@[expose] public section

namespace LevelledHE

open Lib.DecCircuit

theorem lem_dec_circuit : Statements.lem_dec_circuit := by
  refine ⟨dec_eq_decoded_bit lem_paillier, ?_⟩
  obtain ⟨decoder, hdecTime, hdec⟩ := lem_decoder
  obtain ⟨levelize, hlevelTime, hlevel⟩ := lem_levelize
  obtain ⟨C, hsize, hdepth, hmajority⟩ := lem_majority
  obtain ⟨hNandTime, hIdentTime⟩ := lane_generators_polytime C hdecTime hlevelTime
  refine ⟨levelLane levelize (nandLane C decoder),
    levelLane levelize (fun p => majorityLane C decoder p 0),
    ⟨hNandTime, hIdentTime, ?_, ?_⟩⟩
  · intro t N ht hN cs hlen hcs
    obtain ⟨hd, hs, hf⟩ := nand_lane_spec hdec hsize hdepth hmajority ht hN hlen hcs
    exact level_lane_spec hlevel _ _ ht hd hs _ hf
  · intro t N ht hN cs hlen hcs
    obtain ⟨hd, hs, hf⟩ := ident_lane_spec hdec hsize hdepth hmajority ht hN hlen hcs
    exact level_lane_spec hlevel _ _ ht hd hs _ hf

end LevelledHE

end
