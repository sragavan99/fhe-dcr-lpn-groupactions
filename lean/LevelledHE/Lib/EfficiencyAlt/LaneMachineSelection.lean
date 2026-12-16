module

public import LevelledHE.Defs.Levelled
public import LevelledHE.Lib.Efficiency.SamplerMachine
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-! Exact bounded-coin selection of the thirty-three lanes of each operand. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Cslib.Encoding Turing.MultiTapeTM
open LevelledHE.Lib.Efficiency (isPPTOn_drawBits drawRun_pure drawRun_bind drawRun_mapM)

private theorem select_lane_ppt :
    IsPPTOn (encList encNat) encNat (fun B => (selectLane B).run) := by
  have hcount : ComputableInPolyTime (fun B : List ℕ => Nat.log 2 B.length)
      (encList encNat) encUnary :=
    ComputableInPolyTime.unary_log_two.comp (ComputableInPolyTime.length_list encNat)
  have hget : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD p.2 0)
      (encProd (encList encNat) encNat) encNat :=
    ComputableInPolyTime.listGetD_binary 0 (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _)
  refine ((isPPTOn_drawBits.preprocess hcount).map_pair hget).congr fun B => ?_
  simp only [selectLane, selectIndex, drawRun_bind, drawRun_pure]

/-- The exact sampler used within Lane before flattening the selected operands. -/
noncomputable def selectLaneRows (operands : List (List ℕ)) : DrawComp (List (List ℕ)) :=
  operands.mapM fun B => (List.range 33).mapM fun _ => selectLane B

private theorem select_row_ppt :
    IsPPTOn (encList encNat) (encList encNat)
      (fun B : List ℕ => ((List.range 33).mapM fun _ => selectLane B).run) := by
  have h := select_lane_ppt.preprocess (ComputableInPolyTime.fst (encList encNat) encNat)
  exact (IsPPTOn.mapMWith h (ComputableInPolyTime.const (List.range 33))).congr
    (fun B => by rw [drawRun_mapM])

/-- On every typed input, including empty bundles, this machine uses the capped draw law
of `selectLaneRows`. It visits the operands in order and makes thirty-three draws each. -/
theorem select_lane_rows_ppt :
    IsPPTOn (encList (encList encNat)) (encList (encList encNat))
      (fun operands => (selectLaneRows operands).run) := by
  refine select_row_ppt.mapM.congr fun operands => ?_
  rw [selectLaneRows, drawRun_mapM]

/-- Every successful machine run returns exactly thirty-three selections for each operand. -/
theorem selected_lane_rows_shape {operands sel : List (List ℕ)}
    (hsel : sel ∈ (ProbComp.eval (selectLaneRows operands).run).support) :
    List.Forall₂ (fun _ row : List ℕ => row.length = 33) operands sel := by
  rw [selectLaneRows, drawRun_mapM, ProbComp.mem_support_mapM_iff] at hsel
  refine hsel.imp fun B row hrow => ?_
  rw [drawRun_mapM, ProbComp.mem_support_mapM_iff] at hrow
  simpa using hrow.length_eq.symm

/-- The flat circuit-generator input has thirty-three rows per operand. -/
theorem selected_lane_rows_flat_length {operands sel : List (List ℕ)}
    (hsel : sel ∈ (ProbComp.eval (selectLaneRows operands).run).support) :
    sel.flatten.length = 33 * operands.length := by
  have h := selected_lane_rows_shape hsel
  clear hsel
  induction h with
  | nil => simp
  | cons hrow _ ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, hrow, ih, Nat.mul_succ,
      Nat.add_comm]

end LevelledHE.Lib.EfficiencyAlt

end
