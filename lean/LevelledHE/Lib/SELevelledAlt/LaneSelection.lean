module

public import LevelledHE.Defs.SE.LevelledMachines
public import LevelledHE.Lib.SELevelled.Distribution
import LevelledHE.Lib.Efficiency.SamplerMachine
import LevelledHE.Lib.SEInfraAlt.RangeMachine
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

namespace LevelledHE.Lib.SELevelledAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime
open SELevelled (eval_draw_bind eval_draw_pure eval_draw_bits)

/-- Part I's bounded-coin selection on a list of pairs. The default also covers empty
bundles, so the machine realizes the law on every typed list. -/
theorem selectLane_isPPTOn :
    IsPPTOn (encList SE.encSEPair) SE.encSEPair (fun B => (SE.selectLane B).run) := by
  let encB := encList SE.encSEPair
  have hcount := unary_log_two.comp (length_list SE.encSEPair)
  have hget : ComputableInPolyTime (fun a : List SE.Pair × ℕ => a.1.getD a.2 (1, 1))
      (encProd encB encNat) SE.encSEPair :=
    listGetD_binary (1, 1) (fst encB encNat) (snd encB encNat)
  refine ((Efficiency.isPPTOn_drawBits.preprocess hcount).map_pair hget).congr fun B => ?_
  rw [SE.selectLane, eval_draw_bind,
    show SE.DrawComp.ofPartI (selectIndex B.length) = SE.drawBits (Nat.log 2 B.length) from rfl,
    eval_draw_bits]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, Function.comp_apply, eval_draw_pure]

private theorem selectLaneRow_isPPTOn :
    IsPPTOn (encList SE.encSEPair) (encList SE.encSEPair)
      (fun B => (SE.DrawComp.run ((List.range 33).mapM fun _ => SE.selectLane B))) := by
  have h := selectLane_isPPTOn.preprocess (fst (encList SE.encSEPair) encNat)
  exact (IsPPTOn.mapMWith h (const (List.range 33))).congr
    (fun B => by rw [SEInfraAlt.seDrawRun_mapM])

/-- The selection phase reuses Part I's ordered probabilistic traversal, with the count of
each operand measured separately. In particular it covers mixed-width closed lanes. -/
theorem selectLaneInputs_isPPTOn :
    IsPPTOn SE.encPairLists SE.encPairLists (fun operands => (SE.selectLaneInputs operands).run) := by
  refine selectLaneRow_isPPTOn.mapM.congr fun operands => ?_
  rw [SE.selectLaneInputs, SEInfraAlt.seDrawRun_mapM]

end LevelledHE.Lib.SELevelledAlt

end
