module

public import LevelledHE.Lib.SEInfraAlt.EvalLayer
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.SECircuit.ParamTable
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

structure SEEvalDescriptor where
  lam : ℕ
  key : SE.EvalKey
  output : ℕ
  normalCount : ℕ
  outputCount : ℕ

enc_structure encSEEvalDescriptor : SEEvalDescriptor where
  lam : encUnary,
  key : encSEEvalKey,
  output : encNat,
  normalCount : encUnary,
  outputCount : encUnary

structure SEEvalState where
  desc : SEEvalDescriptor
  pending : SchemeSchedule
  previous : List (List SE.Pair)

enc_structure encSEEvalState : SEEvalState where
  desc : encSEEvalDescriptor,
  pending : encSchemeSchedule,
  previous : (SE.encPairLists)

def SEEvalState.layer (s : SEEvalState) : SEEvalLayerInput :=
  let d := s.desc
  let i := d.key.L - s.pending.length
  ⟨d.lam, d.key.N, d.key.layerTables (SE.params d.lam) i,
    d.output, s.pending.tail.isEmpty, d.normalCount, d.outputCount, s.previous, s.pending.headD []⟩

theorem evalState_layer_polyTime :
    ComputableInPolyTime SEEvalState.layer encSEEvalState encSEEvalLayerInput := by
  have h := id' (encIn := encSEEvalState)
  have hd := encSEEvalState_desc_polyTime h
  have hp := encSEEvalState_pending_polyTime h
  have hlam := encSEEvalDescriptor_lam_polyTime hd
  have hk := encSEEvalDescriptor_key_polyTime hd
  have hL := encSEEvalKey_L_polyTime hk
  have hi := unary_sub' hL (length_list' hp)
  have hb := unary_add' ((SECircuit.paramGamma_unary.comp Efficiency.unary_logLam).comp hlam) (const 1)
  have hTables := listTakeWithInput
    (listDropWithInput (encSEEvalKey_transitions_polyTime hk) (unary_mul' hi hb)) hb
  have hLast := (listIsEmpty' (encList encSchemeScheduledNode)).comp
    ((listTail (encList encSchemeScheduledNode)).comp hp)
  have hHead := listHeadDWithInput hp (const [])
  exact encSEEvalLayerInput_mk_polyTime hlam (encSEEvalKey_N_polyTime hk) hTables
    (encSEEvalDescriptor_output_polyTime hd) hLast (encSEEvalDescriptor_normalCount_polyTime hd)
    (encSEEvalDescriptor_outputCount_polyTime hd) (encSEEvalState_previous_polyTime h) hHead

def SEEvalState.advance (s : SEEvalState) (previous : List (List SE.Pair)) : SEEvalState :=
  ⟨s.desc, s.pending.tail, previous⟩

private theorem evalState_advance_polyTime :
    ComputableInPolyTime (fun p : SEEvalState × List (List SE.Pair) => p.1.advance p.2)
      (encProd encSEEvalState SE.encPairLists) encSEEvalState := by
  have s := fst encSEEvalState SE.encPairLists
  exact encSEEvalState_mk_polyTime (encSEEvalState_desc_polyTime s)
    ((listTail (encList encSchemeScheduledNode)).comp (encSEEvalState_pending_polyTime s))
    (snd encSEEvalState SE.encPairLists)

noncomputable def stepEvalState (s : SEEvalState) : ProbComp SEEvalState :=
  if s.pending.isEmpty then pure s else s.advance <$> drawEvalLayer s.layer

theorem stepEvalState_ppt : IsPPTOn encSEEvalState encSEEvalState stepEvalState := by
  have h := (drawEvalLayer_ppt.preprocess evalState_layer_polyTime).map_with
    (f := SEEvalState.advance) evalState_advance_polyTime
  have hEmpty := (listIsEmpty' (encList encSchemeScheduledNode)).comp (encSEEvalState_pending_polyTime id')
  exact IsPPTOn.cond hEmpty (id' (encIn := encSEEvalState)).isPPTOn h

theorem evalState_hasWork_polyTime :
    ComputableInPolyTime (fun s : SEEvalState => if s.pending.length = 0 then [] else [true])
      encSEEvalState encBits := by
  have hEmpty := (listIsEmpty' (encList encSchemeScheduledNode)).comp (encSEEvalState_pending_polyTime id')
  refine (ite (encMid := encBits) hEmpty (const []) (const [true])).of_enc_eq fun s => ?_
  change encBits (if s.pending.length = 0 then [] else [true]) =
    encBits (if s.pending.isEmpty then [] else [true])
  cases s.pending <;> rfl

theorem stepEvalState_pending {s : SEEvalState} (hs : 0 < s.pending.length)
    {z : SEEvalState} (hz : z ∈ (stepEvalState s).eval.support) :
    z.pending.length + 1 = s.pending.length := by
  cases h : s.pending with
  | nil => simp [h] at hs
  | cons row rest =>
    rw [stepEvalState, ite_eq_right (by simp [h]), ProbComp.eval_map, PMF.mem_support_map_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp only [SEEvalState.advance, h, List.tail_cons, List.length_cons]

end LevelledHE.Lib.SEInfraAlt

end
