module

public import LevelledHE.Lib.SEInfraAlt.AppendixMultiplier
public import LevelledHE.Lib.Decoder.LevelizeTime
import LevelledHE.Lib.DecCircuit.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open DecCircuit (LaneInput decoderAt majorityLane nandLane laneConstants)
open Arith (HasNandCode encNandCode fin_parameter fin_index_unary)

private abbrev encRawLane := LevelledHE.encLaneCircuitInput

private theorem readLane {α : Type} {enc : α ↪ List Bool}
    {p : α → LaneInput} (hp : ComputableInPolyTime p enc encRawLane) :
    ComputableInPolyTime (fun a => (p a).1) enc encUnary ∧
    ComputableInPolyTime (fun a => (p a).2.1) enc encNat ∧
    ComputableInPolyTime (fun a => (p a).2.2) enc (encList (encList encNat)) :=
  ⟨hp.fst', hp.snd'.fst', hp.snd'.snd'⟩

private theorem rawLaneWidth :
    ComputableInPolyTime (fun p : LaneInput => 4 * p.1) encRawLane encUnary :=
  unary_mul' (const 4) (readLane (id' (encIn := encRawLane))).1

private theorem rawLaneArity :
    ComputableInPolyTime (fun p : LaneInput => 4 * p.1 + 2) encRawLane encNat :=
  unary_to_binary.comp (unary_add' rawLaneWidth (const 2))

private theorem decoderAt_code (offset : ℕ) : HasNandCode
    (fun q : Σ _ : LaneInput, Fin 33 => decoderAt SE.appendixDecoder q.1 offset q.2)
    (Circuit.encWithFinUnary encRawLane (fun _ => 33)) := by
  have hp := fin_parameter encRawLane (fun _ => 33)
  have hi := fin_index_unary encRawLane (fun _ => 33)
  obtain ⟨ht, hN, hrows⟩ := readLane hp
  have hx := listGetDWithInput hrows (unary_add' (const offset) hi) []
  have hread : ComputableInPolyTime
      (fun c : Σ n, Circuit nandSignature n 1 => (c.1, c.2.code))
      encNandCircuit (encProd encUnary encNandCode) :=
    of_eq fun _ => rfl
  exact hread.snd'.comp (appendixDecoder_polyTime.comp (ht.prod (hN.prod hx)))

/-- Raw-code specialization of Part I's `DecCircuit.lane_generators_polytime` for the SE
decoder and fixed 33-input majority. Selector restriction and levelization come afterwards. -/
private theorem rawMajorityLane_code (offset : ℕ) :
    HasNandCode (fun p : LaneInput => majorityLane SE.appendixMajority SE.appendixDecoder p offset)
      encRawLane := by
  unfold majorityLane
  apply Circuit.computableInPolyTime_code_comp rawLaneArity (const SE.appendixMajority.code)
  exact Circuit.computableInPolyTime_code_append rawLaneArity
    (Circuit.computableInPolyTime_code_pi rawLaneArity (const 33) (decoderAt_code offset))
    (Arith.suffix_wiring_code rawLaneWidth (const 2))

private theorem rawNandLane_code :
    HasNandCode (nandLane SE.appendixMajority SE.appendixDecoder) encRawLane := by
  unfold nandLane
  exact Circuit.computableInPolyTime_code_comp rawLaneArity
    (const (Circuit.oneGate (σ := nandSignature) .nand (id : Fin 2 → Fin 2)).code)
    (Circuit.computableInPolyTime_code_append rawLaneArity (rawMajorityLane_code 0)
      (rawMajorityLane_code 33))

private abbrev encPair : SE.Pair ↪ List Bool := encProd encNat encNat

private abbrev encPairInput : (ℕ × ℕ × ℕ × SE.Pair) ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encNat encPair))

private abbrev encLane := SE.encLaneCircuitInput

private theorem lane_t :
    ComputableInPolyTime (fun p : SE.LaneCircuitInput => p.1) encLane encUnary :=
  fst encUnary _

private theorem lane_ell :
    ComputableInPolyTime (fun p : SE.LaneCircuitInput => p.2.1) encLane encUnary :=
  (snd encUnary _).fst'

private theorem lane_N :
    ComputableInPolyTime (fun p : SE.LaneCircuitInput => p.2.2.1) encLane encNat :=
  (snd encUnary _).snd'.fst'

private theorem lane_pairs :
    ComputableInPolyTime (fun p : SE.LaneCircuitInput => p.2.2.2) encLane (encList encPair) :=
  (snd encUnary _).snd'.snd'

private theorem laneConfig_polyTime
    (hPair : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × SE.Pair =>
      SE.pairDecList p.1 p.2.1 p.2.2.1 p.2.2.2) encPairInput (encList encNat)) :
    ComputableInPolyTime (fun p : SE.LaneCircuitInput =>
      (p.1, p.2.2.1, p.2.2.2.map (SE.pairDecList p.1 p.2.1 p.2.2.1))) encLane encRawLane := by
  let cfg := encProd encUnary (encProd encUnary encNat)
  have hcfg := lane_t.prod (lane_ell.prod lane_N)
  have hparam := fst cfg encPair
  have hpair := snd cfg encPair
  have hprepare := hparam.fst'.prod (hparam.snd'.fst'.prod (hparam.snd'.snd'.prod hpair))
  have hrows := mapWith (hPair.comp hprepare) hcfg lane_pairs
  exact lane_t.prod (lane_N.prod hrows)

private def restrictionWires (t ell : ℕ) : Fin (4 * t + 2) → Fin (ell + 2) :=
  Fin.addCases (fun i : Fin (4 * t) => SE.decSelectorWire ell i) (Fin.natAdd ell)

private theorem decSelectorWire_val (ell i : ℕ) :
    (SE.decSelectorWire ell i).val =
      if i = 0 then ell + 1 else if i - 1 < ell then i - 1 else ell := by
  unfold SE.decSelectorWire
  split_ifs <;> rfl

private theorem restrictionWires_val (t ell : ℕ) (i : Fin (4 * t + 2)) :
    (restrictionWires t ell i).val =
      if i.val < 4 * t then
        if i.val = 0 then ell + 1 else if i.val - 1 < ell then i.val - 1 else ell
      else ell + (i.val - 4 * t) := by
  induction i using Fin.addCases with
  | left j =>
      simp only [restrictionWires, Fin.addCases_left, Fin.val_castAdd, j.isLt, ite_true,
        decSelectorWire_val]
  | right j =>
      have h : ¬ 4 * t + j.val < 4 * t := by omega
      simp only [restrictionWires, Fin.addCases_right, Fin.val_natAdd, h, ite_false,
        Nat.add_sub_cancel_left]

private theorem restrictionWires_code :
    HasNandCode (fun p : SE.LaneCircuitInput =>
      Circuit.wiring nandSignature (restrictionWires p.1 p.2.1)) encLane := by
  let m (p : SE.LaneCircuitInput) := 4 * p.1 + 2
  apply Circuit.computableInPolyTime_code_wiring (m := m)
    (unary_add' (unary_mul' (const 4) lane_t) (const 2))
  have hp := fin_parameter encLane m
  have w := (unary_mul' (const 4) lane_t).comp hp
  have ell := lane_ell.comp hp
  have i := fin_index_unary encLane m
  have previous := unary_sub' i (const 1)
  have inner := (Arith.unary_lt' i (const 1)).ite (unary_add' ell (const 1))
    ((Arith.unary_lt' previous ell).ite previous ell)
  have index := (Arith.unary_lt' i w).ite inner (unary_add' ell (unary_sub' i w))
  apply unary_to_binary.comp (index.of_enc_eq ?_)
  intro q
  rw [restrictionWires_val]
  simp only [decide_eq_true_eq, Nat.lt_one_iff, Function.comp_apply]

private theorem laneDepth_polyTime :
    ComputableInPolyTime (fun p : SE.LaneCircuitInput => paramΓ p.1) encLane encUnary := by
  have h := (unary_clog_const 2).comp (unary_mul' (const 64) (unary_add' lane_t (const 1)))
  exact unary_add' (unary_mul' (const 9) ((unary_pow 3).comp h)) (const 1)

private theorem restrictAndLevel_polyTime {C : (p : SE.LaneCircuitInput) → NandCircuit (4 * p.1) 1}
    (hC : HasNandCode C encLane) :
    ComputableInPolyTime (fun p : SE.LaneCircuitInput =>
      Decoder.levelize (paramΓ p.1, ⟨p.2.1 + 2, SE.restrictDecInputs p.1 p.2.1 (C p)⟩))
      encLane encLeveledCircuit := by
  have arity := unary_add' lane_ell (const 2)
  have restricted : HasNandCode (fun p => SE.restrictDecInputs p.1 p.2.1 (C p)) encLane :=
    Circuit.computableInPolyTime_code_comp (unary_to_binary.comp arity) hC restrictionWires_code
  exact Decoder.levelize_polytime.comp
    (laneDepth_polyTime.prod (Arith.nand_single_polytime_of_code arity restricted))

/-- Adapt Part I's `DecCircuit.lane_generators_polytime` to the two frozen SE generators.
The padded pair-decoder list is generated for every encoded input, and then the existing
majority/NAND code is restricted to the selector wires and levelized by the actual levelizer. -/
theorem laneGenerators_polyTime_of_pairDecList
    (hPair : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × SE.Pair =>
      SE.pairDecList p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encNat (encProd encNat encNat)))) (encList encNat)) :
    ComputableInPolyTime SE.laneNandGen SE.encLaneCircuitInput encLeveledCircuit ∧
      ComputableInPolyTime SE.laneIdentGen SE.encLaneCircuitInput encLeveledCircuit := by
  have hcfg := laneConfig_polyTime hPair
  exact ⟨restrictAndLevel_polyTime (rawNandLane_code.comp hcfg),
    restrictAndLevel_polyTime ((rawMajorityLane_code 0).comp hcfg)⟩

end LevelledHE.Lib.SEInfraAlt

end
