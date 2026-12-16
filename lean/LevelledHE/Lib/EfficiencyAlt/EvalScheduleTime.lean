module

public import LevelledHE.Lib.EfficiencyAlt.EvalSchedule
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-! Polynomial-time computation of the ordered Eval schedule. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

abbrev encEvalGateCode : EvalGateCode ↪ List Bool := Circuit.encGate encNandOp
abbrev encNumberedGate : NumberedGate ↪ List Bool := encProd encNat (encList encNat)
abbrev encScheduledNode : ScheduledNode ↪ List Bool := encSilentOption (encProd encBool (encList encNat))
abbrev encEvalSchedule : List (List ScheduledNode) ↪ List Bool := encList (encList encScheduledNode)

enc_structure encEvalScheduleData : EvalScheduleData where
  inputCount : encUnary,
  layerCount : encUnary,
  outputWire : encNat,
  gates : (encList encEvalGateCode),
  kept : (encList encNumberedGate),
  depths : (encList encUnary)

private theorem numberedGates_polytime :
    ComputableInPolyTime (fun p : ℕ × List EvalGateCode => numberedGates p.1 p.2)
      (encProd encUnary (encList encEvalGateCode)) (encList encNumberedGate) := by
  unfold numberedGates
  apply mapWithInput (by polytime)
  have hp := fst (encProd encUnary (encList encEvalGateCode)) encUnary
  have hi := snd (encProd encUnary (encList encEvalGateCode)) encUnary
  have hw := unary_to_binary.comp (unary_add' hp.fst' hi)
  exact hw.prod (listGetDWithInput hp.snd' hi (.nand, [])).snd'

private theorem keepGate_polytime :
    ComputableInPolyTime (fun p : (ℕ × List NumberedGate) × NumberedGate => keepGate p.1.1 p.2 p.1.2)
      (encProd (encProd encNat (encList encNumberedGate)) encNumberedGate) (encList encNumberedGate) := by
  let encIn := encProd (encProd encNat (encList encNumberedGate)) encNumberedGate
  have hp := fst (encProd encNat (encList encNumberedGate)) encNumberedGate
  have hg := snd (encProd encNat (encList encNumberedGate)) encNumberedGate
  have hq := fst encIn encNumberedGate
  have ht := snd encIn encNumberedGate
  have hr := anyWithInput (test := fun (p : (ℕ × List NumberedGate) × NumberedGate)
      (g : NumberedGate) => g.2.contains p.2.1) hp.snd' (contains ht.snd' (hg.fst'.comp hq))
  unfold keepGate
  exact ite (bool_or' (beq hg.fst' hp.fst') hr) (cons' hg hp.snd') hp.snd'

private theorem keptGates_polytime :
    ComputableInPolyTime (fun p : ℕ × List NumberedGate => keptGates p.1 p.2)
      (encProd encNat (encList encNumberedGate)) (encList encNumberedGate) := by
  have hrev := (listReverse encNumberedGate).comp (snd encNat (encList encNumberedGate))
  have hfold := foldlWith_of_bounded_growth (encB := encList encNumberedGate)
    (step := fun out state gate => keepGate out gate state) (fst encNat (encList encNumberedGate)) hrev
    (const []) keepGate_polytime (growth := fun p => 2 * (encList encNumberedGate p.2).length + 1)
    (by growth_poly) (by
      intro p state value hmem
      have hlen := length_le_encList_of_mem encNumberedGate (List.mem_reverse.mp hmem)
      change (encNumberedGate value).length ≤ (encList encNumberedGate p.2).length at hlen
      unfold keepGate
      split
      · simp only [encList_cons, List.length_append, length_delimit]
        omega
      · omega)
  refine hfold.of_enc_eq fun p => ?_
  change encList encNumberedGate (keptGates p.1 p.2) =
    encList encNumberedGate (p.2.reverse.foldl (fun state g => keepGate p.1 g state) [])
  rw [List.foldl_reverse]
  rfl

private theorem consumerDepth_polytime :
    ComputableInPolyTime (fun p : List NumberedGate × List ℕ × ℕ => consumerDepth p.1 p.2.1 p.2.2)
      (encProd (encList encNumberedGate) (encProd (encList encUnary) encNat)) encUnary := by
  let encIn := encProd (encList encNumberedGate) (encProd (encList encUnary) encNat)
  have hgs := fst (encList encNumberedGate) (encProd (encList encUnary) encNat)
  have hdata := snd (encList encNumberedGate) (encProd (encList encUnary) encNat)
  have hp := fst encIn encNumberedGate
  have hg := snd encIn encNumberedGate
  have hfiltered := filterWithInput (test := fun (p : List NumberedGate × List ℕ × ℕ)
      (g : NumberedGate) => g.2.contains p.2.2) hgs (contains hg.snd' (hdata.snd'.comp hp))
  have hvals := mapWithInput (f := fun (p : List NumberedGate × List ℕ × ℕ)
      (g : NumberedGate) => p.2.1.getD g.1 0) hfiltered
    (listGetD_binary (encA := encUnary) 0 (hdata.fst'.comp hp) hg.fst')
  exact (unary_foldl_max 0).comp hvals

private theorem evalScheduleData_polytime :
    ComputableInPolyTime (fun p : ℕ × EvalCircuit => evalScheduleData p.1 p.2.1 p.2.2.code)
      (encProd encUnary encNandCircuit) encEvalScheduleData := by
  have hread : ComputableInPolyTime (fun c : EvalCircuit => (c.1, c.2.code))
      encNandCircuit (encProd encUnary (Circuit.encCode encNandOp)) :=
    of_eq fun _ => rfl
  have hc := hread.comp (snd encUnary encNandCircuit)
  have hL := fst encUnary encNandCircuit
  have hn := hc.fst'
  have hg := hc.snd'.fst'
  have hout := listGetDWithInput hc.snd'.snd' (const 0) 0
  have hng := hn.prod hg
  have hkeep := keptGates_polytime.comp (hout.prod (numberedGates_polytime.comp hng))
  have hd := (Circuit.computableInPolyTime_rawDepthTable (σ := nandSignature) encNandOp).comp hng
  exact encEvalScheduleData_mk_polyTime hn hL hout hg hkeep hd

private theorem scheduledNode_polytime :
    ComputableInPolyTime (fun p : (EvalScheduleData × ℕ) × ℕ => scheduledNode p.1.1 p.1.2 p.2)
      (encProd (encProd encEvalScheduleData encUnary) encUnary) encScheduledNode := by
  let encIn := encProd (encProd encEvalScheduleData encUnary) encUnary
  have hp := fst (encProd encEvalScheduleData encUnary) encUnary
  have hw := snd (encProd encEvalScheduleData encUnary) encUnary
  have hb := unary_to_binary.comp hw
  have hk := hp.snd'
  have hn := encEvalScheduleData_inputCount_polyTime hp.fst'
  have hL := encEvalScheduleData_layerCount_polyTime hp.fst'
  have ho := encEvalScheduleData_outputWire_polyTime hp.fst'
  have hg := encEvalScheduleData_gates_polyTime hp.fst'
  have hs := encEvalScheduleData_kept_polyTime hp.fst'
  have ht := encEvalScheduleData_depths_polyTime hp.fst'
  have hdepth := listGetDWithInput ht hw 0
  have htop := consumerDepth_polytime.comp (hs.prod (ht.prod hb))
  have hkeep := anyWithInput (test := fun (p : (EvalScheduleData × ℕ) × ℕ)
      (g : NumberedGate) => g.1 == p.2) hs
    (beq (snd encIn encNumberedGate).fst' (hb.comp (fst encIn encNumberedGate)))
  have hoperands := (listGetDWithInput hg (unary_sub' hw hn) (.nand, [])).snd'
  have hkept : ComputableInPolyTime
      (fun p : (EvalScheduleData × ℕ) × ℕ => decide (p.1.1.kept.any (fun g => g.1 == p.2) = true))
      encIn encBool := hkeep.of_enc_eq fun p => by cases p.1.1.kept.any (fun g => g.1 == p.2) <;> rfl
  have hguard := decide_and (unary_le' hk hL) (decide_and
    (decide_or (unary_lt' hw hn) hkept)
    (decide_or (decide_eq' hk hdepth)
      (decide_or (decide_and (unary_lt' hdepth hk) (unary_lt' hk htop))
        (decide_and (decide_eq' hb ho) (unary_lt' hdepth hk)))))
  let encPayload := encProd encBool (encList encNat)
  have hnand := (optionSome encPayload).comp ((const true).prod hoperands)
  have hident := (optionSome encPayload).comp ((const false).prod (cons' hb (const [])))
  exact ite_decide hguard
    (ite_decide (decide_and (unary_le' hn hw) (decide_eq' hdepth hk)) hnand hident)
    (const none)

private theorem scheduleRow_polytime :
    ComputableInPolyTime (fun p : EvalScheduleData × ℕ => scheduleRow p.1 p.2)
      (encProd encEvalScheduleData encUnary) (encList encScheduledNode) := by
  let encP := encProd encEvalScheduleData encUnary
  have hd := fst encEvalScheduleData encUnary
  have hg := encEvalScheduleData_gates_polyTime hd
  have hn := encEvalScheduleData_inputCount_polyTime hd
  have hlen := unary_add' hn (length_list' hg)
  have hq := fst encP encUnary
  have hk := unary_add' hq.snd' (const 1)
  exact mapWithInput (range.comp hlen)
    (scheduledNode_polytime.comp ((hq.fst'.prod hk).prod (snd encP encUnary)))

/-- One deterministic polynomial-time machine computes the complete ordered schedule on the
frozen circuit encoding and unary level bound. -/
theorem evalSchedule_polytime :
    ComputableInPolyTime evalSchedule (encProd encUnary encNandCircuit) encEvalSchedule := by
  let encIn := encProd encUnary encNandCircuit
  exact mapWithInput (range.comp (fst encUnary encNandCircuit))
    (scheduleRow_polytime.comp ((evalScheduleData_polytime.comp (fst encIn encUnary)).prod
      (snd encIn encUnary)))

end LevelledHE.Lib.EfficiencyAlt

end
