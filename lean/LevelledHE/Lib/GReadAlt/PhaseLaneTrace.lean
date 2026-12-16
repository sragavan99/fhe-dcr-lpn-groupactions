module

public import LevelledHE.Lib.GReadAlt.FormLaneTrace
public import LevelledHE.Lib.GSetupAlt.PhaseProgramTrace

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G P2 Lib.GSetupAlt
open CommandTrace (Remaining)

set_option maxHeartbeats 1000000

/-- The Phase register with room for every raw term and its capped trial sequence. -/
def placedPhaseQubits (x : PlacedPhaseInput) : ℕ :=
  phaseQubits x.1.b x.1.width x.1.J x.1.v x.1.terms.length

theorem placedPhaseQubits_binary :
    ComputableInPolyTime placedPhaseQubits encPlacedPhaseInput encNat := by
  have hx := fst encPhaseFieldsUnary encNat
  have hb := hx.fst'
  have hw := hx.snd'.snd'.fst'
  have hparams := hx.snd'.snd'.snd'
  have hcap := phaseTermCap_unary.comp (hparams.fst'.prod hparams.snd'.fst')
  have htrial := rawTrialSize_binary.comp (hb.prod hw)
  have ht := unary_to_binary.comp ((length_list _).comp hparams.snd'.snd')
  exact binary_add' (const 1) (binary_mul' ht (binary_mul' (unary_to_binary.comp hcap) htrial))

def phaseLaneFields (x : PlacedPhaseInput) (header : ℕ) : PlacedLaneFields :=
  ((x.1.b, x.1.order, header), x.1.width, x.2, x.2 + placedPhaseQubits x)

private theorem phaseLaneFields_polyTime : ComputableInPolyTime
    (fun x : PlacedPhaseInput × ℤ => phaseLaneFields x.1 (phaseLabelValue x.2 x.1.1.order))
    (encProd encPlacedPhaseInput encIntBin) encPlacedLaneFields := by
  have hx := fst encPlacedPhaseInput encIntBin
  have hf := hx.fst'
  have hb := hf.fst'
  have ho := hf.snd'.fst'
  have hw := hf.snd'.snd'.fst'
  have hbase := hx.snd'
  have hs := binary_add' hbase (placedPhaseQubits_binary.comp hx)
  have hh := phaseLabelValue_polyTime.comp ((snd encPlacedPhaseInput encIntBin).prod ho)
  exact (hb.prod (ho.prod hh)).prod (hw.prod (hbase.prod hs))

/-- Run the placed Phase trace and form a lane on its retained accumulator. -/
def phaseLaneTrace (x : PlacedPhaseInput) : CommandTrace (List Bool) := do
  let header ← placedPhaseTrace x
  header.elim (pure (zeroLane ⟨x.1.b⟩).word)
    (fun z => placedLaneTrace (phaseLaneFields x (phaseLabelValue z x.1.order)))

theorem phaseLaneTrace_polyTime : TracePolyTime phaseLaneTrace encPlacedPhaseInput encBits := by
  let ei := encProd encPlacedPhaseInput encSignedOption
  have hx := fst encPlacedPhaseInput encSignedOption
  have hb := hx.fst'.fst'
  have hz := zeroLaneWord_polyTime.comp hb
  have hf := TracePolyTime.pure hz
  have hy := placedLaneTrace_polyTime.comp (phaseLaneFields_polyTime.comp
    (((fst ei encIntBin).fst').prod (snd ei encIntBin)))
  exact placedPhaseTrace_polyTime.bind
    (body := fun x header => header.elim (pure (zeroLane ⟨x.1.b⟩).word)
      (fun z => placedLaneTrace (phaseLaneFields x (phaseLabelValue z x.1.order))))
    (TracePolyTime.optionElim (snd encPlacedPhaseInput encSignedOption) hf hy)

theorem phaseLaneTrace_remaining (x : PlacedPhaseInput) : Remaining (phaseLaneTrace x) := by
  unfold phaseLaneTrace
  apply (placedPhaseTrace_remaining x).bind
  intro header
  cases header with
  | none => exact CommandTrace.remaining_pure _
  | some z => exact placedLaneTrace_remaining _

/-- The placed Phase lane replays the original typed program on every observation history. -/
theorem branch_phaseLaneProgramRaw (p : Grid) (order width J v base : ℕ)
    (terms : List (RawPointPair width × ℚ)) :
    ProgramTrace.branch (fun i => base + i.val)
      (G.Lane.word <$> phaseLaneProgramRaw p order width J v terms) =
      phaseLaneTrace (placedRawInput p.b order width J v base terms) := by
  let q := phaseQubits p.b width J v terms.length
  let n := q + laneCoinQubits p
  let w (i : Fin n) := base + i.val
  let phaseWires : Fin q ↪ Fin n := Fin.castAddEmb (laneCoinQubits p)
  let acc := phaseWires (phaseAccumulator p.b width J v terms.length)
  let coins : Fin (laneCoinQubits p) ↪ Fin n := Fin.natAddEmb q
  let phase := (phaseProgramRaw p.b order width J v terms).rewire phaseWires
  let finish (header : Option (ZMod order)) : Program p.b width n (G.Lane p) :=
    match header with
    | none => pure (zeroLane p)
    | some h => completeLane p order h.val acc coins
  change ProgramTrace.branch w (G.Lane.word <$> (phase >>= finish)) = _
  have hw : w ∘ phaseWires = fun i : Fin q => base + i.val := rfl
  have hc (i : Fin (laneCoinQubits p)) : w (coins i) = base + q + i.val :=
    (Nat.add_assoc _ _ _).symm
  rw [ProgramTrace.branch_map, ProgramTrace.branch_bind']
  unfold phase
  rw [ProgramTrace.branch_rewire, hw, branch_phaseProgramRaw]
  simp only [map_bind, bind_map_left]
  unfold phaseLaneTrace
  congr 1
  funext header
  cases header with
  | none => rfl
  | some z =>
    rw [← ProgramTrace.branch_map]
    change ProgramTrace.branch w (G.Lane.word <$> completeLane p order ((z : ZMod order).val) acc coins) = _
    rw [branch_completeLane p order _ acc coins w (base + q) hc]
    simp only [Option.elim_some, phaseLabelValue_eq]
    have hb : w acc = base := by
      change base + 0 = base
      exact Nat.add_zero _
    simp only [hb, phaseLaneFields, placedPhaseQubits, placedRawInput, phaseFields, PhaseInput.ofRaw,
      PhaseFields.b, PhaseFields.order, PhaseFields.width, PhaseFields.J, PhaseFields.v, PhaseFields.terms,
      List.length_map, q]
    rfl

end LevelledHE.Lib.GReadAlt

end
