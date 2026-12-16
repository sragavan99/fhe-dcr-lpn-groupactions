module

public import LevelledHE.Lib.GInfraAlt.GateMachine
public import LevelledHE.Lib.GRead.ExpansionRead
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! # Evaluating a truth-table row on the gate input tape -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead GSetupAlt Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- Sum the mask digits assigned to a lane. -/
def assignedSum (p : Grid) (mask lane : ℕ) : ℕ :=
  ((List.range p.r).map (assignmentDigit mask p.uBits p.r lane)).sum

private abbrev encAssigned := encProd encUnary (encProd encNat encUnary)

private theorem polyTime_assignedSum :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => assignedSum ⟨x.1⟩ x.2.1 x.2.2)
      encAssigned encNat := by
  have hp := fst encAssigned encUnary
  have hb := hp.fst'
  have hu := gridUBits_unary.comp hb
  have hr := gridR_unary.comp hb
  have hmask := hp.snd'.fst'
  have hlane := hp.snd'.snd'
  have hk := snd encAssigned encUnary
  have hshift := unary_to_binary.comp (unary_mul' (unary_add' (unary_mul' hlane hr) hk) hu)
  have hd := binary_mod' (binary_shiftRight' hmask hshift) (binary_two_pow.comp hu)
  exact (binary_sum.comp (mapWithInput (range.comp (gridR_unary.comp
    (fst encUnary (encProd encNat encUnary)))) hd)).of_enc_eq fun _ => rfl

/-- Evaluate one lane on the formal digits from the assignment mask. -/
def rawFormalLane (p : Grid) (mask lane : ℕ) (word : List Bool) : Bool :=
  let angle := P2.bitNat (word.getD 0 false) + 2 * P2.bitNat (word.getD 1 false)
  let turn := expansionOffset p.U angle + assignedSum p mask lane
  word.getD 2 false ^^ !(turn % p.U / (p.U / 2) == 0)

private theorem polyTime_rawFormalLane :
    ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List Bool => rawFormalLane ⟨x.1.1⟩ x.1.2.1 x.1.2.2 x.2)
      (encProd encAssigned encBits) encBool := by
  have hp := fst encAssigned encBits
  have hw := snd encAssigned encBits
  have hbit (i : ℕ) := bitsGetDWithInput hw (const i) false
  have hnat (i : ℕ) := (hbit i).ite' (const 1) (const 0) (encMid := encNat)
  have hangle := binary_add' (hnat 0) (binary_mul' (const 2) (hnat 1))
  have hU := gridU_binary.comp hp.fst'
  have hoff := binary_mul' (binary_sub' (const 5) hangle) (binary_div' hU (const 4))
  have hturn := binary_add' hoff (polyTime_assignedSum.comp hp)
  have hmsb := binary_div' (binary_mod' hturn hU) (binary_div' hU (const 2))
  have hout := bool_xor.comp ((hbit 2).prod (bool_not.comp (hmsb.beq (const 0))))
  exact hout.of_enc_eq fun x => by
    simp only [rawFormalLane, expansionOffset, Function.comp_apply, P2.bitNat]

private theorem rawFormalLane_eq (p : Grid) (hp : 1 ≤ p.b) (mask : ℕ)
    (side : Bool) (j : Fin p.c) (lane : Lane p) :
    rawFormalLane p mask (P2.bitNat side * p.c + j.val) lane.word =
      (lane.outcome ^^ gridMSB p.U (laneOffset p.U lane.theta +
        ((List.ofFn fun k : Fin p.r => (List.ofFn fun t : Fin p.uBits =>
          2 ^ t.val * P2.bitNat (mask.testBit (GateVariable.index (p := p) ((side, j), k, t)))).sum).sum : ℕ))) := by
  simp only [rawFormalLane, List.getD_eq_getElem?_getD, lane_prefix_angle, lane_prefix_outcome,
    expansionOffset_msb p hp]
  have hs : assignedSum p mask (P2.bitNat side * p.c + j.val) =
      ((List.ofFn fun k : Fin p.r => (List.ofFn fun t : Fin p.uBits =>
        2 ^ t.val * P2.bitNat (mask.testBit (GateVariable.index (p := p) ((side, j), k, t)))).sum).sum) := by
    unfold assignedSum
    rw [← List.map_coe_finRange_eq_range, List.map_map, List.finRange, List.map_ofFn]
    apply congrArg List.sum
    apply congrArg List.ofFn
    funext k
    exact assignmentDigit_eq p mask side j k
  rw [hs]
  cases gridMSB p.U (laneOffset p.U lane.theta + _ : ℤ) <;> rfl

/-- Take the majority of the formal lane values in an operand bundle. -/
def rawFormalVote (p : Grid) (mask : ℕ) (side : Bool) (bundle : List Bool) : Bool :=
  majorityBit ((List.range p.c).map fun j =>
    rawFormalLane p mask (P2.bitNat side * p.c + j) (gateBundleLane p bundle j))

private abbrev encVote := encProd encUnary (encProd encNat (encProd encBool encBits))

private theorem polyTime_rawFormalVote :
    ComputableInPolyTime (fun x : ℕ × ℕ × Bool × List Bool =>
      rawFormalVote ⟨x.1⟩ x.2.1 x.2.2.1 x.2.2.2) encVote encBool := by
  have hx := fst encVote encUnary
  have hj := snd encVote encUnary
  have hb := hx.fst'
  have hm := hx.snd'.fst'
  have hs := hx.snd'.snd'.fst'
  have hbun := hx.snd'.snd'.snd'
  have hword := polyTime_gateBundleLane.comp ((hb.prod hbun).prod hj)
  have hslot := unary_add' (hs.ite' (const 201) (const 0)) hj
  have hrow : ComputableInPolyTime (fun x : (ℕ × ℕ × Bool × List Bool) × ℕ =>
      rawFormalLane ⟨x.1.1⟩ x.1.2.1 (P2.bitNat x.1.2.2.1 * 201 + x.2)
        (gateBundleLane ⟨x.1.1⟩ x.1.2.2.2 x.2)) (encProd encVote encUnary) encBool :=
    (polyTime_rawFormalLane.comp ((hb.prod (hm.prod hslot)).prod hword)).of_enc_eq (fun x => by
      cases h : x.1.2.2.1 <;> simp [Function.comp_apply, P2.bitNat, h])
  let vote (x : ℕ × ℕ × Bool × List Bool) (j : ℕ) :=
    rawFormalLane ⟨x.1⟩ x.2.1 (P2.bitNat x.2.2.1 * 201 + j)
      (gateBundleLane ⟨x.1⟩ x.2.2.2 j)
  have hrange : ComputableInPolyTime (fun _ : ℕ × ℕ × Bool × List Bool => List.range 201)
      encVote (encList encUnary) := range.comp (const 201)
  have hvotes := mapToBitsWithInput (f := vote) hrange hrow
  have hc := bitsCountWithInput hvotes (const true)
  refine (unary_lt' (const 201) (unary_mul' (const 2) hc)).of_enc_eq ?_
  intro x
  simp only [rawFormalVote, majorityBit, List.length_map, List.length_range]
  rfl

private theorem rawFormalVote_eq (p : Grid) (hp : 1 ≤ p.b) (mask : ℕ)
    (side : Bool) (lanes : Fin p.c → Lane p) :
    rawFormalVote p mask side (bundleWord (List.ofFn lanes)) =
      majorityBit (List.ofFn fun j : Fin p.c => (lanes j).outcome ^^ gridMSB p.U
        (laneOffset p.U (lanes j).theta + ((List.ofFn fun k : Fin p.r =>
          (List.ofFn fun t : Fin p.uBits =>
            2 ^ t.val * P2.bitNat (mask.testBit (GateVariable.index (p := p) ((side, j), k, t)))).sum).sum : ℕ))) := by
  unfold rawFormalVote
  apply congrArg majorityBit
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.finRange, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply, gateBundleLane_bundleWord, rawFormalLane_eq p hp mask side j]

/-- Compute the gate truth bit at one assignment mask using the tape encodings. -/
def rawGateTruth (x : GateInput) (mask : ℕ) : Bool :=
  let p : Grid := ⟨gateInputBitLength x⟩
  let l := rawFormalVote p mask false x.2.2.1
  let r := rawFormalVote p mask true x.2.2.2
  x.2.1.getD (2 * P2.bitNat l + P2.bitNat r) false

theorem polyTime_rawGateTruth :
    ComputableInPolyTime (fun x : GateInput × ℕ => rawGateTruth x.1 x.2)
      (encProd encGateInput encNat) encBool := by
  have hx := fst encGateInput encNat
  have hm := snd encGateInput encNat
  have hb := polyTime_gateInputBitLength.comp hx
  have hi := (snd encNat (encProd encBits (encProd encBits encBits))).comp hx
  have hl := polyTime_rawFormalVote.comp (hb.prod (hm.prod ((const false).prod hi.snd'.fst')))
  have hr := polyTime_rawFormalVote.comp (hb.prod (hm.prod ((const true).prod hi.snd'.snd')))
  have hnat {f : GateInput × ℕ → Bool} (h : ComputableInPolyTime f (encProd encGateInput encNat) encBool) :
      ComputableInPolyTime (fun x => P2.bitNat (f x)) (encProd encGateInput encNat) encUnary := by
    exact (h.ite' (const 1) (const 0) (encMid := encUnary)).of_enc_eq fun _ => rfl
  exact (bitsGetDWithInput hi.fst' (unary_add' (unary_mul' (const 2) (hnat hl)) (hnat hr)) false).of_enc_eq
    fun _ => rfl

theorem rawGateTruth_eq (p : Grid) (hp : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) (mask : ℕ) :
    rawGateTruth (gateInput p F left right) mask =
      gateFormalRead F left right (fun v => mask.testBit v.index) := by
  have hp' : (⟨p.b⟩ : Grid) = p := by cases p; rfl
  unfold rawGateTruth
  dsimp only
  rw [gateInputBitLength_eq p hp, hp']
  simp only [gateInput, rawFormalVote_eq p hp,
    gateFormalRead, gateLaneAt, Bool.false_eq_true, ↓reduceIte]
  generalize majorityBit (List.ofFn _) = l
  generalize majorityBit (List.ofFn _) = r
  cases l <;> cases r <;> rfl

end LevelledHE.Lib.GInfraAlt
end
