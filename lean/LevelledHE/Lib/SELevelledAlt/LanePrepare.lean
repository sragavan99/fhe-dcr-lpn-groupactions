module

public import LevelledHE.Lib.SELevelledAlt.LaneSelection
public import LevelledHE.Lib.SEInfraAlt.PairDecoderTime
import LevelledHE.Lib.SEInfraAlt.ReadTiming
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture

@[expose] public section

namespace LevelledHE.Lib.SELevelledAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

/-- The generated slot circuit preserves the order of the selected pairs. -/
noncomputable def laneSelectedCircuit (a : SE.LaneInput) (selected : List (List SE.Pair)) :
    LeveledCircuit :=
  let p := SE.params a.lam
  SE.laneCircuit p.t p.ell a.N (if a.nand then .nand else .ident) selected

/-- Both generated circuits use the exact short-exponent pair decoder. This
preprocessing follows Part I's `LaneMachinePrepare.generate_lane_state_polyTime`. -/
theorem laneSelectedCircuit_polyTime :
    ComputableInPolyTime (fun a : SE.LaneInput × List (List SE.Pair) =>
      laneSelectedCircuit a.1 a.2) (encProd SE.encSELaneInput SE.encPairLists) encLeveledCircuit := by
  have ha := fst SE.encSELaneInput SE.encPairLists
  have hs := snd SE.encSELaneInput SE.encPairLists
  have hlam := SE.encSELaneInput_lam_polyTime ha
  have ht := SEInfraAlt.readParamsT_unary.comp hlam
  have he := SEInfraAlt.readParamsEll_unary.comp hlam
  have hN := SE.encSELaneInput_N_polyTime ha
  have hflat := (flatten SE.encSEPair).comp hs
  have hinput := ht.prod (he.prod (hN.prod hflat))
  have hNand := SEInfraAlt.laneNandGen_polyTime.comp hinput
  have hIdent := SEInfraAlt.laneIdentGen_polyTime.comp hinput
  refine ((SE.encSELaneInput_nand_polyTime ha).ite hNand hIdent).of_enc_eq ?_
  rintro ⟨⟨lam, N, tables, nand, operands⟩, selected⟩
  cases nand <;> rfl

/-- Capture the lane input for use by the later slot phase and produce its
generated circuit by the frozen sequence of operand draws. -/
theorem laneSelectCircuit_isPPTOn :
    IsPPTOn SE.encSELaneInput (encProd SE.encSELaneInput encLeveledCircuit)
      (fun a => (fun selected => (a, laneSelectedCircuit a selected)) <$>
        (SE.selectLaneInputs a.operands).run) := by
  have hselect := selectLaneInputs_isPPTOn.preprocess (SE.encSELaneInput_operands_polyTime id')
  refine (hselect.map_pair ((fst SE.encSELaneInput SE.encPairLists).prod
    laneSelectedCircuit_polyTime)).congr fun a => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map]
  exact PMF.bind_pure_comp _ _

end LevelledHE.Lib.SELevelledAlt

end
