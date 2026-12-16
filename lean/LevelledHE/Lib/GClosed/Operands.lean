module

public import LevelledHE.Lib.GClosed.Controller
public import CslibFrontier.Foundations.Data.Nat.Log2

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib.Circuits

variable {F : ActionFamily} {p : Params} {D : GroupAction p.b} {C : P2.BooleanCircuit}

theorem closedSetting_good_tagged_bundle (s : ClosedEvalSetting F p D C) (bit : Bool)
    (lanes : List (Lane p.grid)) :
    LaneVotes.IsGood (7 / 10) s.correct bit (lanes.map Sum.inr) ↔ closedGoodBundle s.key.secret bit lanes := by
  rw [closedGoodBundle_iff]
  unfold LaneVotes.IsGood LaneVotes.correctCount
  rw [List.length_map, List.filter_map, List.length_map]
  rfl

theorem closedSetting_operand_bundle (s : ClosedEvalSetting F p D C)
    (stages : List (ClosedStage p.grid)) (hlen : stages.length = s.gates.length)
    (hwidth : ∀ v : Fin s.gates.length,
      (stages[v.val]?.getD default).lanes.length = closedLaneCount p v)
    (u : Fin s.gates.length) (w : Wire C.1 C.2.size)
    (hlive : w ∈ P2.closedOutputCone C) (hBefore : w.toNat < (s.gates.get u).wire) :
    let fresh := fun i => (s.input i).isFresh
    let bundle := closedOperandBundle (closedSettingRawInput s) s.gates (stages.take u.val) w.toNat
    let trace : s.Trace := closedTraceOfStages (closedLaneCount p) stages
    trace.bundle s.inputBundle (closedLiveWire fresh w hlive) = bundle.map Sum.inr ∧
      bundle.length ≤ closedLaneCapacity p s.gates.length ∧
      ∃ k : ℕ, bundle.length = 2 ^ k := by
  let fresh := fun i => (s.input i).isFresh
  let trace : s.Trace := closedTraceOfStages (closedLaneCount p) stages
  let index := closedGateIndex s.gates w.toNat
  let prior := stages.take u.val
  let bundle := closedOperandBundle (closedSettingRawInput s) s.gates prior w.toNat
  change trace.bundle s.inputBundle (closedLiveWire fresh w hlive) = bundle.map Sum.inr ∧
    bundle.length ≤ closedLaneCapacity p s.gates.length ∧ ∃ k : ℕ, bundle.length = 2 ^ k
  by_cases hindex : index < s.gates.length
  · let v : Fin s.gates.length := ⟨index, hindex⟩
    have hv : v.val < u.val :=
      closedGateIndex_lt_of_wire_lt u w.toNat hindex hBefore
    have hwire : closedLiveWire fresh w hlive = .gate v := by
      apply Wire.toNat_injective
      rw [closedLiveWire_code, closedOperandCode]
      change (if index < s.gates.length then C.1 + index else w.toNat) = C.1 + index
      rw [ite_eq_left hindex]
    let stage := stages[v.val]?.getD default
    have ht : prior[index]? = some stage := by
      have hv' : v.val < stages.length := hlen.symm ▸ v.isLt
      change (stages.take u.val)[v.val]? = some (stages[v.val]?.getD default)
      rw [List.getElem?_take_of_lt hv, List.getElem?_eq_getElem hv']
      rfl
    have hb : bundle = stage.lanes := by
      unfold bundle closedOperandBundle
      change prior[s.gates.findIdx (fun gate => gate.wire == w.toNat)]? = some stage at ht
      rw [ht]
    have hcap : stage.lanes.length ≤ closedLaneCapacity p s.gates.length := by
      rw [hwidth v]
      exact closedLaneCount_le p v
    have hpow : ∃ k : ℕ, stage.lanes.length = 2 ^ k := by
      rw [hwidth v]
      exact closedLaneCount_isPow p v
    rw [hb]
    refine ⟨?_, hcap, hpow⟩
    rw [hwire]
    exact closedTagStage_lanes stage (hwidth v)
  · have hMissing : prior[index]? = none := by
      apply List.getElem?_eq_none
      have h : prior.length ≤ u.val := List.length_take_le u.val stages
      exact h.trans (u.isLt.le.trans (Nat.le_of_not_gt hindex))
    cases w with
    | gate v =>
      exact False.elim (hindex (closedGateIndex_lt (nand_closedGate_mem fresh hlive)))
    | input i =>
      have hf : fresh i = false := by
        cases h : fresh i
        · rfl
        · exact False.elim (hindex (closedGateIndex_lt (initial_closedGate_mem hlive h)))
      have hw := closedLiveWire_input_false hlive hf
      rcases closedInput_spec s i with ⟨pair, he, _⟩ | ⟨lanes, he, hlen', _⟩
      · have h : (s.input i).isFresh = false := hf
        rw [he] at h
        exact False.elim (Bool.noConfusion h)
      · have hb : bundle = lanes := by
          unfold bundle closedOperandBundle
          change prior[s.gates.findIdx (fun gate => gate.wire == (Wire.input (gateCount := C.2.size) i).toNat)]? =
            none at hMissing
          rw [hMissing, Wire.toNat_input, closedSettingRawInput_at, he]
        rw [hw, hb]
        have hh : trace.bundle s.inputBundle (.input i) = lanes.map Sum.inr := by
          simp only [LaneVotes.Trace.bundle, ClosedEvalSetting.inputBundle, he]
        refine ⟨hh, ?_, ?_⟩
        · rw [hlen']
          exact Nat.le_max_left _ _
        · exact ⟨_, hlen'⟩

theorem closedIdentity_fits (p : Params) (n : ℕ) (bundle : List (Lane p.grid))
    (h : bundle.length ≤ closedLaneCapacity p n) :
    (EvalLaneInput.identity bundle).selectionBits ≤ closedSelectionCapacity p n := by
  unfold EvalLaneInput.selectionBits closedSelectionCapacity
  calc
    _ ≤ p.c * Nat.log2 (closedLaneCapacity p n) := Nat.mul_le_mul_left _ (Nat.log2_mono_le h)
    _ ≤ 2 * p.c * Nat.log2 (closedLaneCapacity p n) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))

theorem closedNand_fits (p : Params) (n : ℕ) (left right : List (Lane p.grid))
    (hl : left.length ≤ closedLaneCapacity p n) (hr : right.length ≤ closedLaneCapacity p n) :
    (EvalLaneInput.nand left right).selectionBits ≤ closedSelectionCapacity p n := by
  unfold EvalLaneInput.selectionBits closedSelectionCapacity
  rw [two_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.log2_mono_le hl))
    (Nat.mul_le_mul_left _ (Nat.log2_mono_le hr))

end LevelledHE.Lib.GClosed
end
