module

public import LevelledHE.Statements.lem_se_dec_circuit
public import LevelledHE.Lib.SECircuit.LaneSpec
public import LevelledHE.Lib.SEInfraAlt.PairDecoderTime
public import LevelledHE.Proofs.lem_se_pair

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Encoding Turing.MultiTapeTM
open Lib.SECircuit
open SE

theorem lem_se_dec_circuit : Statements.lem_se_dec_circuit := by
  refine ⟨?_, ⟨Lib.SEInfraAlt.laneNandGen_polyTime, Lib.SEInfraAlt.laneIdentGen_polyTime, ?_, ?_⟩⟩
  · intro lam htests π N hN c x hc hx
    have h := decSE_eq_bitX π.t π.ell N (keyModulus_decoder_bounds htests.t_ge hN).1
      htests.arity_le c hc x hx
    refine ⟨h, ?_⟩
    rintro ⟨μ, hμ⟩
    exact h.trans ((lem_se_pair π N x hN).2.2.2.2.2.2.2 c μ hμ).1
  · intro lam htests π N hN cs hcs _
    obtain ⟨hn, hw⟩ := keyModulus_decoder_bounds htests.t_ge hN
    exact laneNand_spec htests.t_ge (Nat.le_trans (Nat.le_succ _) htests.arity_le) hn hw cs hcs
  · intro lam htests π N hN cs hcs _
    obtain ⟨hn, hw⟩ := keyModulus_decoder_bounds htests.t_ge hN
    exact laneIdent_spec htests.t_ge (Nat.le_trans (Nat.le_succ _) htests.arity_le) hn hw cs hcs

end LevelledHE

end
