module

public import LevelledHE.Lib.GInfraAlt.GateTruthMachine
import LevelledHE.Lib.GRead.ExpansionMasks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit

/-! # The bounded Boolean expansion on a multitape machine -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- One pass of the Boolean subset transform on a bit tape. -/
def gateMobiusPass (count : ℕ) (table : List Bool) (bit : ℕ) : List Bool :=
  (List.range count).map fun mask =>
    let old := table.getD mask false
    if mask.testBit bit then old ^^ table.getD (mask - 2 ^ bit) false else old

private abbrev encPass := encProd (encProd encUnary encBits) encUnary

private theorem polyTime_gateMobiusPass :
    ComputableInPolyTime (fun x : (ℕ × List Bool) × ℕ => gateMobiusPass x.1.1 x.1.2 x.2)
      encPass encBits := by
  have hx := fst encPass encUnary
  have hm := snd encPass encUnary
  have hm' := unary_to_binary.comp hm
  have wt := binary_two_pow.comp hx.snd'
  have test := binary_testBit_binary hm' (unary_to_binary.comp hx.snd')
  have hidx := binary_to_unary_bounded (binary_sub' hm' wt) hm (fun _ => Nat.sub_le _ _)
  have hold := bitsGetDWithInput hx.fst'.snd' hm false
  have hprev := bitsGetDWithInput hx.fst'.snd' hidx false
  have hstep : ComputableInPolyTime (fun x : ((ℕ × List Bool) × ℕ) × ℕ =>
      if x.2.testBit x.1.2 then (x.1.1.2.getD x.2 false ^^ x.1.1.2.getD (x.2 - 2 ^ x.1.2) false)
      else x.1.1.2.getD x.2 false) (encProd encPass encUnary) encBool :=
    test.ite' (bool_xor.comp (hold.prod hprev)) hold
  exact mapToBitsWithInput
    (f := fun x mask => if mask.testBit x.2 then
      (x.1.2.getD mask false ^^ x.1.2.getD (mask - 2 ^ x.2) false) else x.1.2.getD mask false)
    (range.comp (fst (encProd encUnary encBits) encUnary).fst') hstep

/-- Clamp expansion storage to the supplied unary loop budget. -/
def gateMaskCount (x : GateInput × ℕ) : ℕ :=
  min x.2 (2 ^ (Grid.mk (gateInputBitLength x.1)).W)

private abbrev encExpandedInput := encProd encGateInput encUnary

private theorem polyTime_gateMaskCount : ComputableInPolyTime gateMaskCount encExpandedInput encUnary :=
  binary_min_unary' (snd encGateInput encUnary)
    (polyTime_gridTwoPowW.comp (polyTime_gateInputBitLength.comp (fst encGateInput encUnary)))

/-- The successive Boolean coefficient tapes after evaluating all assignment masks. -/
def gateMobiusTable (x : GateInput × ℕ) : List Bool :=
  let n := gateMaskCount x
  (List.range (Grid.mk (gateInputBitLength x.1)).W).foldl (gateMobiusPass n)
    ((List.range n).map (rawGateTruth x.1))

private theorem polyTime_gateMobiusTable :
    ComputableInPolyTime gateMobiusTable encExpandedInput encBits := by
  have hx := fst encExpandedInput encUnary
  have hi := snd encExpandedInput encUnary
  have hrow := polyTime_rawGateTruth.comp (hx.fst'.prod (unary_to_binary.comp hi))
  have hinit := mapToBitsWithInput (f := fun (x : GateInput × ℕ) i => rawGateTruth x.1 i)
    (range.comp polyTime_gateMaskCount) hrow
  have hsteps := range.comp (polyTime_gridW_unary.comp
    (polyTime_gateInputBitLength.comp (fst encGateInput encUnary)))
  refine foldlWith_of_bounded_growth (step := gateMobiusPass) polyTime_gateMaskCount hsteps
    hinit polyTime_gateMobiusPass (growth := gateMaskCount) ?_ ?_
  · simpa only [encUnary_apply, List.length_replicate] using polyTime_gateMaskCount.polyBounded_length
  · intro x table bit _
    simp [gateMobiusPass]

/-- Emit the masks with nonzero coefficients in increasing order. -/
def gateMachineMasks (x : GateInput × ℕ) : List ℕ :=
  (List.range (gateMaskCount x)).filter fun mask => (gateMobiusTable x).getD mask false

theorem polyTime_gateMachineMasks :
    ComputableInPolyTime gateMachineMasks (encProd encGateInput encUnary) (encList encNat) := by
  have htab := polyTime_gateMobiusTable.comp (fst encExpandedInput encUnary)
  have hi := snd encExpandedInput encUnary
  have hout := filterWithInput (test := fun x i => (gateMobiusTable x).getD i false)
    (range.comp polyTime_gateMaskCount) (bitsGetDWithInput htab hi false)
  exact (map unary_to_binary |>.comp hout).of_enc_eq fun x => by
    simp only [Function.comp_apply, gateMachineMasks, List.map_id_fun', id_eq]

private theorem arrayOfFn_toList_range {α : Type} (n : ℕ) (f : ℕ → α) :
    (Array.ofFn (fun i : Fin n => f i.val)).toList = (List.range n).map f := by
  rw [Array.toList_ofFn, ← List.map_coe_finRange_eq_range, List.map_map, List.finRange, List.map_ofFn]
  rfl

private theorem gateMobiusPass_toList (bits bit : ℕ) (table : Array Bool) :
    gateMobiusPass (2 ^ bits) table.toList bit =
      (Array.ofFn fun i : Fin (2 ^ bits) =>
        let old := table[i.val]?.getD false
        if i.val.testBit bit then old ^^ table[i.val - 2 ^ bit]?.getD false else old).toList := by
  rw [arrayOfFn_toList_range _ (fun i =>
    let old := table[i]?.getD false
    if i.testBit bit then old ^^ table[i - 2 ^ bit]?.getD false else old)]
  simp only [gateMobiusPass, List.getD_eq_getElem?_getD, Array.getElem?_toList]

private theorem gateMaskCount_eq (p : Grid) (hp : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) :
    gateMaskCount (gateInput p F left right, gateClock p) = 2 ^ p.W := by
  have hp' : (⟨p.b⟩ : Grid) = p := by cases p; rfl
  unfold gateMaskCount
  dsimp only
  rw [gateInputBitLength_eq p hp, hp', min_eq_right]
  unfold gateClock
  omega

private theorem gateMobiusTable_eq (p : Grid) (hp : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) :
    gateMobiusTable (gateInput p F left right, gateClock p) =
      (binaryMobius p.W (fun m => gateFormalRead F left right (fun v => m.testBit v.index))).toList := by
  unfold gateMobiusTable binaryMobius
  dsimp only
  have hp' : (⟨p.b⟩ : Grid) = p := by cases p; rfl
  rw [gateMaskCount_eq p hp, gateInputBitLength_eq p hp, hp']
  have htruth : rawGateTruth (gateInput p F left right) =
      fun m => gateFormalRead F left right (fun v => m.testBit v.index) :=
    funext (rawGateTruth_eq p hp F left right)
  rw [htruth, ← arrayOfFn_toList_range]
  generalize List.range p.W = steps
  induction steps using List.reverseRecOn with
  | nil => rfl
  | append_singleton steps bit ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, gateMobiusPass_toList]

theorem gateMachineMasks_eq (p : Grid) (hp : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) :
    gateMachineMasks (gateInput p F left right, gateClock p) =
      (gateExpansion p F left right).map gateMonomialMask := by
  rw [gateMachineMasks, gateMaskCount_eq p hp, gateMobiusTable_eq p hp, gateExpansion_masks]
  simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList]

end LevelledHE.Lib.GInfraAlt
end
