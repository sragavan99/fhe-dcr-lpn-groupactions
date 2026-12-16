module

public import LevelledHE.Lib.GReadAlt.FormLaneWord
public import LevelledHE.Lib.GReadAlt.TablesTrace
public import LevelledHE.Lib.GReadAlt.LaneOperations

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

set_option maxHeartbeats 1000000

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open P2 G Lib.GSetupAlt

/-- The header fields, point width, retained-wire index, and first coin-wire index. -/
abbrev PlacedLaneFields := LaneWeightFields × ℕ × ℕ × ℕ

abbrev encPlacedLaneFields : PlacedLaneFields ↪ List Bool :=
  encProd encLaneWeightFields (encProd encUnary (encProd encNat encNat))

abbrev DrawRows := List (List ℕ)

def finishLaneAtAngle (f : PlacedLaneFields) (draws : DrawRows) (angle : ℕ) : CommandTrace (List Bool) := do
  let theta := angle % 4
  let result ← quarterTurnTrace f.2.2.1 theta
  pure (formedLaneWord f.1 theta result draws)

def finishSuccessfulLane (f : PlacedLaneFields) (draws : DrawRows) : CommandTrace (List Bool) := do
  let tables := laneTablesQubits f.1.1 (Grid.mk f.1.1).primes
  let angle ← fairNatTrace (f.2.2.2 + tables) 2
  finishLaneAtAngle f draws angle

/-- Form the lane on its retained wire and the contiguous fresh table and angle wires. -/
def placedLaneTrace (f : PlacedLaneFields) : CommandTrace (List Bool) := do
  let draws ← laneTablesTrace (f.2.2.2, f.1.1, (Grid.mk f.1.1).primes)
  draws.elim (pure (zeroLane ⟨f.1.1⟩).word) (finishSuccessfulLane f)

private abbrev encPlacedDraws := encProd encPlacedLaneFields encTableDraws
private abbrev encPlacedAngle := encProd encPlacedDraws encNat

private theorem finishLaneAtAngle_polyTime : TracePolyTime
    (fun x : (PlacedLaneFields × DrawRows) × ℕ => finishLaneAtAngle x.1.1 x.1.2 x.2)
    encPlacedAngle encBits := by
  let placement := encProd encUnary (encProd encNat encNat)
  let wirePair := encProd encNat encNat
  let run := encProd encPlacedAngle encBool
  have hx := fst encPlacedDraws encNat
  have hpos := (snd encLaneWeightFields placement).comp ((fst encPlacedLaneFields encTableDraws).comp hx)
  have hw := (fst encNat encNat).comp ((snd encUnary wirePair).comp hpos)
  have ht := binary_mod' (snd encPlacedDraws encNat) (const 4)
  have harg : ComputableInPolyTime (fun x : (PlacedLaneFields × DrawRows) × ℕ =>
      (x.1.1.2.2.1, x.2 % 4)) encPlacedAngle (encProd encNat encNat) := hw.prod ht
  have hmeasure := quarterTurnTrace_polyTime.comp harg
  have hheader := ((fst encLaneWeightFields placement).comp ((fst encPlacedLaneFields encTableDraws).comp hx)).comp
    (fst encPlacedAngle encBool)
  have hdraws := ((snd encPlacedLaneFields encTableDraws).comp hx).comp (fst encPlacedAngle encBool)
  have houtArgs : ComputableInPolyTime (fun x : ((PlacedLaneFields × DrawRows) × ℕ) × Bool =>
      (x.1.1.1.1, x.1.2 % 4, x.2, x.1.1.2)) run encFormedLaneWordArgs :=
    hheader.prod ((ht.comp (fst encPlacedAngle encBool)).prod ((snd encPlacedAngle encBool).prod hdraws))
  have hout := ComputableInPolyTime.comp formedLaneWord_polyTime houtArgs
  unfold finishLaneAtAngle
  exact hmeasure.bind (TracePolyTime.pure hout)

private theorem finishSuccessfulLane_polyTime : TracePolyTime
    (fun x : PlacedLaneFields × DrawRows => finishSuccessfulLane x.1 x.2) encPlacedDraws encBits := by
  let wirePair := encProd encNat encNat
  let placement := encProd encUnary wirePair
  have hx := fst encPlacedLaneFields encTableDraws
  have hhead := (fst encLaneWeightFields placement).comp hx
  have hb := (fst encUnary (encProd encNat encNat)).comp hhead
  have hpos := (snd encLaneWeightFields placement).comp hx
  have hbase := (snd encNat encNat).comp ((snd encUnary wirePair).comp hpos)
  have haddr := binary_add' hbase (unary_to_binary.comp (gridLaneTableCoins_unary.comp hb))
  have ha : ComputableInPolyTime (fun x : PlacedLaneFields × DrawRows =>
      (x.1.2.2.2 + laneTablesQubits x.1.1.1 (Grid.mk x.1.1.1).primes, 2))
      encPlacedDraws (encProd encNat encUnary) := haddr.prod (const 2)
  unfold finishSuccessfulLane
  exact (fairNatTrace_polyTime.comp ha).bind finishLaneAtAngle_polyTime

private theorem placedLaneTraceArgs_polyTime : ComputableInPolyTime
    (fun f : PlacedLaneFields => (f.2.2.2, f.1.1, (Grid.mk f.1.1).primes))
    encPlacedLaneFields encTablesTraceArgs := by
  let wirePair := encProd encNat encNat
  let placement := encProd encUnary wirePair
  have hhead := fst encLaneWeightFields placement
  have hb := (fst encUnary (encProd encNat encNat)).comp hhead
  have hbase := (snd encNat encNat).comp ((snd encUnary wirePair).comp (snd encLaneWeightFields placement))
  exact hbase.prod (hb.prod (gridPrimes_unary.comp hb))

theorem placedLaneTrace_polyTime : TracePolyTime placedLaneTrace encPlacedLaneFields encBits := by
  let input := encProd encPlacedLaneFields encTablesTraceResult
  have hf := fst encPlacedLaneFields encTablesTraceResult
  have hd := snd encPlacedLaneFields encTablesTraceResult
  let placement := encProd encUnary (encProd encNat encNat)
  have hb := (fst encUnary (encProd encNat encNat)).comp ((fst encLaneWeightFields placement).comp hf)
  have hyArgs : ComputableInPolyTime (fun x : (PlacedLaneFields × Option DrawRows) × DrawRows =>
      (x.1.1, x.2)) (encProd input encTableDraws) encPlacedDraws :=
    (hf.comp (fst input encTableDraws)).prod (snd input encTableDraws)
  have hy := finishSuccessfulLane_polyTime.comp hyArgs
  have hz := zeroLaneWord_polyTime.comp hb
  have hn := TracePolyTime.pure hz
  have h := TracePolyTime.optionElim (test := fun x : PlacedLaneFields × Option DrawRows => x.2) hd hn hy
  unfold placedLaneTrace
  exact (laneTablesTrace_polyTime.comp placedLaneTraceArgs_polyTime).bind h

theorem placedLaneTrace_remaining (f : PlacedLaneFields) (history : List Bool) :
    (placedLaneTrace f history).2.2.length ≤ history.length := by
  let trace := laneTablesTrace (f.2.2.2, f.1.1, (Grid.mk f.1.1).primes) history
  have h := laneTablesTrace_remaining (f.2.2.2, f.1.1, (Grid.mk f.1.1).primes) history
  change ((trace.2.1.elim (CommandTrace.pure (zeroLane ⟨f.1.1⟩).word) (finishSuccessfulLane f)) trace.2.2).2.2.length ≤ _
  cases trace.2.1 with
  | none => exact h
  | some rows => exact (show ((trace.2.2.drop 2).drop 1).length ≤ trace.2.2.length by
      rw [List.drop_drop, List.length_drop]
      exact Nat.sub_le _ _).trans h

private theorem branch_fairNat_bind {b width n count : ℕ} {α : Type}
    (place : Fin n → ℕ) (wires : Fin count → Fin n) (base : ℕ)
    (h : ∀ i, place (wires i) = base + i.val) (next : ℕ → Program b width n α) :
    ProgramTrace.branch place (fairWord wires >>= fun bits => next (wordNat bits)) =
      (fairNatTrace base count >>= fun value => ProgramTrace.branch place (next value)) := by
  have he : (fairWord (κ := b) (width := width) wires >>= fun bits => next (wordNat bits)) =
      (wordNat <$> fairWord wires) >>= next := by
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
  rw [he, ProgramTrace.branch_bind', branch_fairNat place wires base h]

/-- Placement preserves the exact output lane, command indices, and recorded coin order. -/
theorem branch_completeLane (p : Grid) {width n : ℕ} (order header : ℕ) (acc : Fin n)
    (coinWires : Fin (laneCoinQubits p) ↪ Fin n) (place : Fin n → ℕ) (base : ℕ)
    (hcoin : ∀ i, place (coinWires i) = base + i.val) :
    ProgramTrace.branch place (G.Lane.word <$> completeLane p (width := width) order header acc coinWires) =
      placedLaneTrace ((p.b, order, header), width, place acc, base) := by
  cases p with
  | mk b =>
    let p := Grid.mk b
    let coins := laneTablesQubits b p.primes
    have ht : place ∘ ((Fin.castAddEmb 2).trans coinWires : Fin coins ↪ Fin n) =
        fun i : Fin coins => base + i.val := by
      funext i
      exact hcoin ((Fin.castAddEmb 2) i)
    have ha (i : Fin 2) :
        place (((Fin.natAddEmb coins).trans coinWires : Fin 2 ↪ Fin n) i) = base + coins + i.val := by
      rw [show place (((Fin.natAddEmb coins).trans coinWires : Fin 2 ↪ Fin n) i) =
        base + (coins + i.val) from hcoin ((Fin.natAddEmb coins) i)]
      omega
    simp only [completeLane, ProgramTrace.branch_map, ProgramTrace.branch_bind',
      ProgramTrace.branch_rewire, map_bind, ht]
    change (ProgramTrace.branch (fun i : Fin (laneTablesQubits b (Grid.mk b).primes) => base + i.val)
      (laneTablesProgram b width (Grid.mk b).primes) >>= _) = _
    rw [branch_laneTablesProgram]
    unfold placedLaneTrace
    congr 1
    funext draws
    cases draws with
    | none => rfl
    | some rows =>
      let next (angle : ℕ) : Program b width n (G.Lane p) := do
        let theta : Fin 4 := ⟨angle % 4, Nat.mod_lt _ (by decide)⟩
        let result ← quarterTurnMeasurement theta acc
        pure { theta, outcome := result, weights := laneWeights p order header
               tables := fun k y => laneTableEntry p k y ((rows[k.val]?.getD [])[y.val]?.getD 0) }
      change G.Lane.word <$> ProgramTrace.branch place (fairWord ((Fin.natAddEmb coins).trans coinWires) >>=
        fun bits => next (wordNat bits)) = finishSuccessfulLane ((b, order, header), width, place acc, base) rows
      rw [branch_fairNat_bind (base := base + coins) _ _ ha next, map_bind]
      unfold finishSuccessfulLane
      congr 1
      funext angle
      simp only [next, ProgramTrace.branch_bind', branch_quarterTurn, map_bind,
        ProgramTrace.branch_pure, map_pure]
      unfold finishLaneAtAngle
      congr 1
      funext result
      rw [formedLaneWord_eq p order header ⟨angle % 4, Nat.mod_lt _ (by decide)⟩ result rows]

abbrev FormLaneInput := LaneWeightFields × ℕ

abbrev encFormLaneInput : FormLaneInput ↪ List Bool := encProd encLaneWeightFields encUnary

def formLaneTrace (x : FormLaneInput) : CommandTrace (List Bool) :=
  placedLaneTrace (x.1, x.2, 0, 1)

theorem formLaneTrace_polyTime : TracePolyTime formLaneTrace encFormLaneInput encBits :=
  placedLaneTrace_polyTime.comp ((fst encLaneWeightFields encUnary).prod
    ((snd encLaneWeightFields encUnary).prod ((const 0).prod (const 1))))

theorem branch_formLane (x : FormLaneInput) :
    ProgramTrace.branch Fin.val
      (G.Lane.word <$> formLaneProgram ⟨x.1.1⟩ x.1.2.1 x.2 x.1.2.2) = formLaneTrace x :=
  branch_completeLane ⟨x.1.1⟩ x.1.2.1 x.1.2.2 _ _ Fin.val 1 (fun _ => rfl)

end LevelledHE.Lib.GReadAlt

end
