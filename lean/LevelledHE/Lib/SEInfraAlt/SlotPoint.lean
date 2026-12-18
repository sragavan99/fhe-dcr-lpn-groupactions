module

public import LevelledHE.Lib.SEInfraAlt.DecPoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev SESlotGiven := SE.SlotInput × List ℕ × List ℕ
abbrev encSESlotGiven : SESlotGiven ↪ List Bool :=
  encProd SE.encSESlotInput (encProd SE.encSECoins SE.encSECoins)

abbrev SlotPoint := SESlotGiven × ℕ
abbrev encSlotPoint : SlotPoint ↪ List Bool := encProd encSESlotGiven encNat

private def slotOperand (a : SlotPoint) (c : SE.Pair) (tape : List ℕ) : ℚ :=
  let input : SE.DecPolyInput := ⟨a.1.1.lam, a.1.1.table.N, c⟩
  seDecPointValue (input, tape, a.2)

private theorem slotOperand_polyTime :
    ComputableInPolyTime (fun p : SlotPoint × SE.Pair × List ℕ => slotOperand p.1 p.2.1 p.2.2)
      (encProd encSlotPoint (encProd SE.encSEPair SE.encSECoins)) encRat := by
  have hp := id' (encIn := encProd encSlotPoint (encProd SE.encSEPair SE.encSECoins))
  have ha := hp.fst'.fst'.fst'
  have hlam := SE.encSESlotInput_lam_polyTime ha
  have hN := SE.encSETransitionData_N_polyTime (SE.encSESlotInput_table_polyTime ha)
  have hdec := SE.encSEDecPolyInput_mk_polyTime hlam hN hp.snd'.fst'
  exact rat_intCast.comp (seDecPointValue_polyTime.comp
    (hdec.prod (hp.snd'.snd'.prod hp.fst'.snd')))

private def slotPointNand (a : SlotPoint) (c₁ c₂ : SE.Pair) : ℚ :=
  1 / 2 - 2 * slotOperand a c₁ a.1.2.1 * slotOperand a c₂ a.1.2.2 / (a.1.1.table.N : ℚ) ^ 4

private def slotPointId (a : SlotPoint) (c : SE.Pair) : ℚ :=
  slotOperand a c a.1.2.1 / (a.1.1.table.N : ℚ) ^ 2

private def slotPointConst (b : Bool) : ℚ := if b then 1 / 2 else 0

/-- Calculate one Boolean value of the slot, keeping the two operand tapes separate. -/
@[no_expose] def seSlotPointValue (a : SESlotGiven) (mask : ℕ) : ℚ :=
  match a.1.gate with
  | .nand c₁ c₂ => slotPointNand (a, mask) c₁ c₂
  | .id c => slotPointId (a, mask) c
  | .const b => slotPointConst b

private theorem slotPointNand_polyTime :
    ComputableInPolyTime (fun p : SlotPoint × (SE.Pair × SE.Pair) =>
      slotPointNand p.1 p.2.1 p.2.2)
      (encProd encSlotPoint (encProd SE.encSEPair SE.encSEPair)) encRat := by
  have hp := id' (encIn := encProd encSlotPoint (encProd SE.encSEPair SE.encSEPair))
  have ha := hp.fst'.fst'
  have hN := SE.encSETransitionData_N_polyTime (SE.encSESlotInput_table_polyTime ha.fst')
  have hleft := slotOperand_polyTime.comp (hp.fst'.prod (hp.snd'.fst'.prod ha.snd'.fst'))
  have hright := slotOperand_polyTime.comp (hp.fst'.prod (hp.snd'.snd'.prod ha.snd'.snd'))
  have hmul := rat_mul' (rat_mul' (const 2) hleft) hright
  have hden := rat_pow' (rat_natCast.comp hN) (const 4)
  exact rat_sub' (const (1 / 2)) (rat_div' hmul hden)

private theorem slotPointId_polyTime :
    ComputableInPolyTime (fun p : SlotPoint × SE.Pair => slotPointId p.1 p.2)
      (encProd encSlotPoint SE.encSEPair) encRat := by
  have hp := id' (encIn := encProd encSlotPoint SE.encSEPair)
  have ha := hp.fst'.fst'
  have hN := SE.encSETransitionData_N_polyTime (SE.encSESlotInput_table_polyTime ha.fst')
  have hnum := slotOperand_polyTime.comp (hp.fst'.prod (hp.snd'.prod ha.snd'.fst'))
  exact rat_div' hnum (rat_pow' (rat_natCast.comp hN) (const 2))

theorem seSlotPointValue_polyTime :
    ComputableInPolyTime (fun p : SlotPoint => seSlotPointValue p.1 p.2) encSlotPoint encRat := by
  have hp := id' (encIn := encSlotPoint)
  have hg := SE.encSESlotInput_gate_polyTime hp.fst'.fst'
  have hc : ComputableInPolyTime (fun p : SlotPoint × Bool => slotPointConst p.2)
      (encProd encSlotPoint encBool) encRat :=
    (snd encSlotPoint encBool).ite (const (1 / 2 : ℚ)) (const 0)
  have h := SE.encSESlotGate_elim_polyTime (encP := encSlotPoint) slotPointNand_polyTime
    slotPointId_polyTime hc
  refine (h.comp (hp.prod hg)).of_enc_eq fun p => ?_
  simp only [Function.comp_apply]
  generalize hv : p.1.1.gate = g
  cases g <;> simp only [seSlotPointValue, SE.encSESlotGate_elim, SE.encSESlotGate_toSum,
    Sum.elim_inl, Sum.elim_inr, hv, slotPointConst]

theorem seSlotPointValue_eq (a : SESlotGiven) (mask : ℕ) :
    let π := (SE.params a.1.lam).toTransitionParams
    let pub := a.1.table.toPublic π
    let coins : SE.SlotCoins π := ![SE.decCoinsOf π a.2.1, SE.decCoinsOf π a.2.2]
    seSlotPointValue a mask =
      SE.slotPsi pub coins a.1.gate (fun i => mask.testBit i.val) := by
  have h (c : SE.Pair) (tape : List ℕ) :
      slotOperand (a, mask) c tape =
        (SE.decPolyValue (a.1.table.toPublic (SE.params a.1.lam).toTransitionParams) c
          (SE.decCoinsOf (SE.params a.1.lam).toTransitionParams tape) (fun i => mask.testBit i.val) : ℚ) :=
    congrArg (fun z : ℤ => (z : ℚ)) (seDecPointValue_eq
      (⟨a.1.lam, a.1.table.N, c⟩, tape, mask) _ rfl)
  dsimp only
  generalize hg : a.1.gate = gate
  cases gate <;> simp only [seSlotPointValue, hg, slotPointNand, slotPointId, slotPointConst,
    SE.slotPsi, h, Matrix.cons_val_zero, Matrix.cons_val_one, SE.TransitionData.toPublic]

end LevelledHE.Lib.SEInfraAlt

end
