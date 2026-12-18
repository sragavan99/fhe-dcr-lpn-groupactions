module

public import LevelledHE.Lib.SEInfraAlt.EvalCone
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

abbrev SchemeScheduledNode := Option (Bool × List ℕ)
abbrev encSchemeScheduledNode : SchemeScheduledNode ↪ List Bool :=
  encOption (encProd encBool (encList encNat))

abbrev SchemeSchedule := List (List SchemeScheduledNode)
abbrev encSchemeSchedule : SchemeSchedule ↪ List Bool := encList (encList encSchemeScheduledNode)

structure SchemeScheduleData where
  arity : ℕ
  bound : ℕ
  output : ℕ
  gates : List SchemeGateCode
  kept : List ℕ
  depths : List ℕ

enc_structure encSchemeScheduleData : SchemeScheduleData where
  arity : encUnary,
  bound : encUnary,
  output : encNat,
  gates : (encList encSchemeGateCode),
  kept : (encList encNat),
  depths : (encList encUnary)

def schemeScheduleData (L : ℕ) (c : SEEvalCircuit) : SchemeScheduleData :=
  let cone : ConeInput := (c.1, c.2.code.1)
  let out := (SE.outWire c.2).toNat
  ⟨c.1, L, out, c.2.code.1, schemeCone cone out, schemeDepthCode c.1 c.2.code.1⟩

theorem schemeScheduleData_polyTime :
    ComputableInPolyTime (fun p : ℕ × SEEvalCircuit => schemeScheduleData p.1 p.2)
      (encProd encUnary SE.encSchemeCircuit) encSchemeScheduleData := by
  have ht := schemeCode_polyTime.comp (snd encUnary SE.encSchemeCircuit)
  have hn := ht.fst'
  have hg := ht.snd'.fst'
  have ho := schemeOutput_polyTime.comp (snd encUnary SE.encSchemeCircuit)
  have hc := hn.prod hg
  exact encSchemeScheduleData_mk_polyTime hn (fst encUnary SE.encSchemeCircuit) ho hg
    (schemeCone_polyTime.comp (hc.prod ho)) (schemeDepthCode_polyTime.comp hc)

def isSchemeNand : SE.SchemeGate → Bool
  | .nand => true
  | _ => false

def schemeScheduleNode (s : SchemeScheduleData) (k w : ℕ) : SchemeScheduledNode :=
  let d := s.depths.getD w 0
  let top := schemeTopConsumer (s.arity, s.gates) s.kept s.depths w
  if k ≤ s.bound ∧ (w < s.arity ∨ s.kept.contains w = true) ∧
      (k = d ∨ (d < k ∧ k < top) ∨ (w = s.output ∧ d < k)) then
    if s.arity ≤ w ∧ d = k then
      let g := s.gates.getD (w - s.arity) defaultSchemeGate
      some (isSchemeNand g.1, g.2)
    else some (false, [w])
  else none

private theorem schemeScheduleNode_polyTime :
    ComputableInPolyTime (fun p : (SchemeScheduleData × ℕ) × ℕ => schemeScheduleNode p.1.1 p.1.2 p.2)
      (encProd (encProd encSchemeScheduleData encUnary) encUnary) encSchemeScheduledNode := by
  let e := encProd (encProd encSchemeScheduleData encUnary) encUnary
  let payload := encProd encBool (encList encNat)
  have h := id' (encIn := e)
  have hs := h.fst'.fst'
  have hk := h.fst'.snd'
  have hw := h.snd'
  have hn := encSchemeScheduleData_arity_polyTime hs
  have hL := encSchemeScheduleData_bound_polyTime hs
  have ho := encSchemeScheduleData_output_polyTime hs
  have hg := encSchemeScheduleData_gates_polyTime hs
  have hKeep := encSchemeScheduleData_kept_polyTime hs
  have hDepth := encSchemeScheduleData_depths_polyTime hs
  have hb := unary_to_binary.comp hw
  have hd := listGetDWithInput hDepth hw 0
  have htop := schemeTopConsumer_polyTime.comp ((hn.prod hg).prod (hKeep.prod (hDepth.prod hb)))
  have hkept := contains hKeep hb
  have hkept' : ComputableInPolyTime
      (fun (p : (SchemeScheduleData × ℕ) × ℕ) => decide (p.1.1.kept.contains p.2 = true)) e encBool :=
    hkept.of_enc_eq fun p => by
      change encBool (decide (p.1.1.kept.contains p.2 = true)) = encBool (p.1.1.kept.contains p.2)
      cases p.1.1.kept.contains p.2 <;> rfl
  have hguard := decide_and (unary_le' hk hL) (decide_and
    (decide_or (unary_lt' hw hn) hkept')
    (decide_or (decide_eq' hk hd)
      (decide_or (decide_and (unary_lt' hd hk) (unary_lt' hk htop))
        (decide_and (decide_eq' hb ho) (unary_lt' hd hk)))))
  have hLine := listGetDWithInput hg (unary_sub' hw hn) defaultSchemeGate
  have hNand := (of_finite (encIn := SE.encSchemeGate) (encOut := encBool) isSchemeNand).comp hLine.fst'
  have hGate := (optionSome payload).comp (hNand.prod hLine.snd')
  have hPad := (optionSome payload).comp ((const false).prod (cons' hb (const [])))
  exact ite_decide hguard (ite_decide (decide_and (unary_le' hn hw) (decide_eq' hd hk)) hGate hPad) (const none)

def nodeIsNand : NodeType → Bool
  | .nand => true
  | .ident => false

def typedSchemeNode {m : ℕ} (c : SE.SchemeCircuit m) (L k : ℕ)
    (w : Wire m c.size) : SchemeScheduledNode :=
  if SE.isNode c L w k then
    some (nodeIsNand (SE.nodeType c w k), (SE.operandWires c w k).map Wire.toNat)
  else none

private def typedWirePresent {m : ℕ} (c : SE.SchemeCircuit m) (w : Wire m c.size) : Bool :=
  match w with
  | .input _ => true
  | .gate _ => decide (w ∈ SE.keptWires c)

/-- Each serialized schedule entry agrees with the frozen node test, gate tag and operand order. -/
theorem schemeScheduleNode_eq {m : ℕ} (c : SE.SchemeCircuit m) (L k : ℕ) (w : Wire m c.size) :
    schemeScheduleNode (schemeScheduleData L ⟨m, c⟩) k w.toNat = typedSchemeNode c L k w := by
  classical
  have hKeep : (schemeCone (m, c.code.1) (SE.outWire c).toNat).contains w.toNat = true ↔
      w ∈ SE.keptWires c := by
    rw [List.contains_iff_mem]
    exact schemeCone_mem c w
  have hOut : w.toNat = (SE.outWire c).toNat ↔ w = SE.outWire c := Wire.toNat_injective.eq_iff
  have hGuard : (w.toNat < m ∨
      (schemeCone (m, c.code.1) (SE.outWire c).toNat).contains w.toNat = true) ↔
      typedWirePresent c w = true := by
    rw [hKeep]
    cases w with
    | input i => simp [typedWirePresent, i.isLt]
    | gate g => simp [typedWirePresent]
  unfold schemeScheduleNode schemeScheduleData typedSchemeNode
  simp only [schemeDepthCode_getD, schemeTopConsumer_eq, hOut, hGuard]
  have hNode : SE.isNode c L w k = true ↔
      k ≤ L ∧
        typedWirePresent c w = true ∧
        (k = SE.layerOf c w ∨ (SE.layerOf c w < k ∧ k < SE.topConsumer c w) ∨
          (w = SE.outWire c ∧ SE.layerOf c w < k)) := by
    unfold SE.isNode
    simp only [typedWirePresent, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc, or_assoc]
    rfl
  simp only [hNode]
  split
  · cases w with
    | input i =>
      simp [Wire.toNat_input, i.isLt.not_ge, SE.operandWires, SE.nodeType, nodeIsNand]
    | gate g =>
      simp only [Wire.toNat_gate, Nat.le_add_right, true_and, Nat.add_sub_cancel_left]
      have hLine : c.code.1.getD g defaultSchemeGate = (c.program.lines g).code :=
        c.program.getD_code g defaultSchemeGate
      by_cases hd : SE.layerOf c (.gate g) = k
      · rw [ite_eq_left hd, SE.operandWires, ite_eq_left hd, schemeGateArgs_code]
        rw [hLine]
        cases hop : (c.program.lines g).op <;> simp [Line.code, SE.nodeType, nodeIsNand, isSchemeNand, hop, hd]
      · have hn : ¬ k = SE.layerOf c (.gate g) := fun hz => hd hz.symm
        rw [ite_eq_right hd, SE.operandWires, ite_eq_right hd]
        cases hop : (c.program.lines g).op <;> simp [SE.nodeType, nodeIsNand, hop, hn]
  · rfl

def schemeScheduleRow (s : SchemeScheduleData) (k : ℕ) : List SchemeScheduledNode :=
  (List.range (s.arity + s.gates.length)).map (schemeScheduleNode s (k + 1))

private theorem schemeScheduleRow_polyTime :
    ComputableInPolyTime (fun p : SchemeScheduleData × ℕ => schemeScheduleRow p.1 p.2)
      (encProd encSchemeScheduleData encUnary) (encList encSchemeScheduledNode) := by
  let e := encProd encSchemeScheduleData encUnary
  have hs := fst encSchemeScheduleData encUnary
  have hn := encSchemeScheduleData_arity_polyTime hs
  have hg := encSchemeScheduleData_gates_polyTime hs
  have hlen := unary_add' hn (length_list' hg)
  have hp := fst e encUnary
  have hk := unary_add' hp.snd' (const 1)
  exact mapWithInput (range.comp hlen)
    (schemeScheduleNode_polyTime.comp ((hp.fst'.prod hk).prod (snd e encUnary)))

def schemeSchedule (L : ℕ) (c : SEEvalCircuit) : SchemeSchedule :=
  (List.range L).map (schemeScheduleRow (schemeScheduleData L c))

theorem schemeSchedule_polyTime :
    ComputableInPolyTime (fun p : ℕ × SEEvalCircuit => schemeSchedule p.1 p.2)
      (encProd encUnary SE.encSchemeCircuit) encSchemeSchedule := by
  let e := encProd encUnary SE.encSchemeCircuit
  exact mapWithInput (range.comp (fst encUnary SE.encSchemeCircuit))
    (schemeScheduleRow_polyTime.comp ((schemeScheduleData_polyTime.comp (fst e encUnary)).prod
      (snd e encUnary)))

theorem schemeScheduleRow_eq {m : ℕ} (c : SE.SchemeCircuit m) (L k : ℕ) :
    schemeScheduleRow (schemeScheduleData L ⟨m, c⟩) k =
      (SE.wireList c).map (typedSchemeNode c L (k + 1)) := by
  unfold schemeScheduleRow schemeScheduleData
  change (List.range (m + c.code.1.length)).map _ = _
  rw [Circuit.length_code_fst, ← schemeWireList_toNat c, List.map_map]
  exact List.map_congr_left (fun w _ => schemeScheduleNode_eq c L (k + 1) w)

end LevelledHE.Lib.SEInfraAlt

end
