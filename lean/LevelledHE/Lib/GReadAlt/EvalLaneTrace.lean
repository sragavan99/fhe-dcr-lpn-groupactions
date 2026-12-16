module

public import LevelledHE.Lib.GReadAlt.PhaseLaneTrace
public import LevelledHE.Lib.GReadAlt.GateBudget
public import LevelledHE.Lib.GLevelledAlt.EvalCoefficients

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G P2 Lib.GSetupAlt Lib.GInfraAlt
open CommandTrace (Remaining)

set_option maxHeartbeats 1000000

abbrev EvalLaneTracePayload := List Bool ⊕ (LaneWords × EvalLaneOperands)
abbrev encEvalLaneTracePayload : EvalLaneTracePayload ↪ List Bool :=
  encSum encBits (encProd encLaneWords encEvalLaneOperands)

abbrev EvalLaneTraceArgs := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × EvalLaneTracePayload

abbrev encEvalLaneTraceArgs : EvalLaneTraceArgs ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd encUnary (encProd encUnary (encProd encUnary
    (encProd encUnary (encProd encNat encEvalLaneTracePayload))))))

abbrev EvalLaneContext := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev encEvalLaneContext : EvalLaneContext ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd encUnary (encProd encUnary (encProd encUnary
    (encProd encUnary encNat)))))

abbrev EvalLaneContext.b (x : EvalLaneContext) := x.1
abbrev EvalLaneContext.order (x : EvalLaneContext) := x.2.1
abbrev EvalLaneContext.width (x : EvalLaneContext) := x.2.2.1
abbrev EvalLaneContext.J (x : EvalLaneContext) := x.2.2.2.1
abbrev EvalLaneContext.v (x : EvalLaneContext) := x.2.2.2.2.1
abbrev EvalLaneContext.capacity (x : EvalLaneContext) := x.2.2.2.2.2.1
abbrev EvalLaneContext.base (x : EvalLaneContext) := x.2.2.2.2.2.2

def evalPhaseInput (x : EvalLaneContext) (terms : List (List Bool × ℚ)) : PlacedPhaseInput :=
  ((x.b, x.order, x.width, x.J, x.v, terms), x.base + x.capacity)

private theorem evalPhaseInput_polyTime : ComputableInPolyTime
    (fun x : EvalLaneContext × List (List Bool × ℚ) => evalPhaseInput x.1 x.2)
    (encProd encEvalLaneContext encPhaseTerms) encPlacedPhaseInput := by
  have hx := fst encEvalLaneContext encPhaseTerms
  have htail := hx.snd'.snd'.snd'.snd'.snd'
  have hbase := binary_add' htail.snd' (unary_to_binary.comp htail.fst')
  exact (hx.fst'.prod (hx.snd'.fst'.prod (hx.snd'.snd'.fst'.prod (hx.snd'.snd'.snd'.fst'.prod
    (hx.snd'.snd'.snd'.snd'.fst'.prod (snd encEvalLaneContext encPhaseTerms)))))).prod hbase

def initialLaneTrace (x : EvalLaneContext) (pair : List Bool) : CommandTrace (List Bool) :=
  phaseLaneTrace (evalPhaseInput x [(pair, 1 / 2)])

private theorem initialLaneTrace_polyTime : TracePolyTime
    (fun x : EvalLaneContext × List Bool => initialLaneTrace x.1 x.2)
    (encProd encEvalLaneContext encBits) encBits := by
  have hterm := (snd encEvalLaneContext encBits).prod (const (encOut := encRat) (1 / 2))
  have hterms := (cons (encProd encBits encRat)).comp (hterm.prod (const []))
  exact phaseLaneTrace_polyTime.comp
    (evalPhaseInput_polyTime.comp ((fst encEvalLaneContext encBits).prod hterms))

abbrev GatePayload := LaneWords × EvalLaneOperands
abbrev encGatePayload : GatePayload ↪ List Bool := encProd encLaneWords encEvalLaneOperands
abbrev GateLaneContext := EvalLaneContext × GatePayload
abbrev encGateLaneContext : GateLaneContext ↪ List Bool := encProd encEvalLaneContext encGatePayload

def gateTerms (x : GateLaneContext) (coins : List Bool) : List (List Bool × ℚ) :=
  let coeff := gateCoefficientKernel gateMachineMasks (gateSelection x.1.b coins x.2.2,
    x.2.1.length + gatePhaseBudget x.1.b)
  x.2.1.zip coeff

private theorem gateTerms_polyTime : ComputableInPolyTime
    (fun x : GateLaneContext × List Bool => gateTerms x.1 x.2)
    (encProd encGateLaneContext encBits) encPhaseTerms := by
  have hx := fst encGateLaneContext encBits
  have hd := hx.snd'.fst'
  have hb := hx.fst'.fst'
  have ho := hx.snd'.snd'
  have hw := snd encGateLaneContext encBits
  have hbudget := unary_add' ((length_list encBits).comp hd) (gatePhaseBudget_unary.comp hb)
  have hgate := gateSelection_polyTime.comp (hb.prod (hw.prod ho))
  have hcoeff := (polyTime_gateCoefficientKernel polyTime_gateMachineMasks).comp (hgate.prod hbudget)
  exact (zip encBits encRat).comp (hd.prod hcoeff)

def selectedGateLaneTrace (x : GateLaneContext) (coins : List Bool) : CommandTrace (List Bool) :=
  phaseLaneTrace (evalPhaseInput x.1 (gateTerms x coins))

private theorem selectedGateLaneTrace_polyTime : TracePolyTime
    (fun x : GateLaneContext × List Bool => selectedGateLaneTrace x.1 x.2)
    (encProd encGateLaneContext encBits) encBits :=
  phaseLaneTrace_polyTime.comp (evalPhaseInput_polyTime.comp
    (((fst encGateLaneContext encBits).fst').prod gateTerms_polyTime))

def gateLaneTrace (x : GateLaneContext) : CommandTrace (List Bool) :=
  let count := evalLaneSelectionCount x.2.2
  if count ≤ x.1.capacity then
    fairWordTrace x.1.base count >>= selectedGateLaneTrace x
  else pure (zeroLane ⟨x.1.b⟩).word

private theorem gateLaneTrace_polyTime : TracePolyTime gateLaneTrace encGateLaneContext encBits := by
  let hx := fst encEvalLaneContext encGatePayload
  let hp := snd encEvalLaneContext encGatePayload
  have hc := hx.snd'.snd'.snd'.snd'.snd'.fst'
  have hb := hx.snd'.snd'.snd'.snd'.snd'.snd'
  have hvotes := evalLaneSelectionCount_unary.comp hp.snd'
  have htest := unary_le' hvotes hc
  have hdraw := fairWordTrace_polyTime.comp (hb.prod hvotes)
  have hfit := hdraw.bind (body := selectedGateLaneTrace) selectedGateLaneTrace_polyTime
  have hzero := TracePolyTime.pure (zeroLaneWord_polyTime.comp hx.fst')
  have h := TracePolyTime.ite htest hfit hzero
  refine h.of_eq fun x => ?_
  simp only [Function.comp_apply, decide_eq_true_eq, gateLaneTrace]
  rfl

/-- Replay either the initial-pair lane or the gate lane at its supplied base address. -/
def evalLaneTrace (b order width J v selectionCapacity base : ℕ)
    (payload : EvalLaneTracePayload) : CommandTrace (List Bool) :=
  let ctx : EvalLaneContext := (b, order, width, J, v, selectionCapacity, base)
  payload.elim (initialLaneTrace ctx) (fun gate => gateLaneTrace (ctx, gate))

theorem evalLaneTrace_polyTime :
    TracePolyTime (fun x : EvalLaneTraceArgs =>
      evalLaneTrace x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2) encEvalLaneTraceArgs encBits := by
  let e := encProd encEvalLaneContext encEvalLaneTracePayload
  have hl : TracePolyTime (fun q : (EvalLaneContext × EvalLaneTracePayload) × List Bool =>
      initialLaneTrace q.1.1 q.2) (encProd e encBits) encBits := by
    have h := initialLaneTrace_polyTime.comp (((fst e encBits).fst').prod (snd e encBits))
    exact h
  have hr : TracePolyTime (fun q : (EvalLaneContext × EvalLaneTracePayload) × GatePayload =>
      gateLaneTrace (q.1.1, q.2)) (encProd e encGatePayload) encBits := by
    have h := gateLaneTrace_polyTime.comp (((fst e encGatePayload).fst').prod (snd e encGatePayload))
    exact h
  have hcase := TracePolyTime.sumElim (snd encEvalLaneContext encEvalLaneTracePayload) hl hr
  have hx := id' (encIn := encEvalLaneTraceArgs)
  have hrest := hx.snd'.snd'.snd'.snd'.snd'
  have hctx : ComputableInPolyTime (fun x : EvalLaneTraceArgs =>
      (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1))
      encEvalLaneTraceArgs encEvalLaneContext :=
    hx.fst'.prod (hx.snd'.fst'.prod (hx.snd'.snd'.fst'.prod (hx.snd'.snd'.snd'.fst'.prod
      (hx.snd'.snd'.snd'.snd'.fst'.prod (hrest.fst'.prod hrest.snd'.fst')))))
  have hargs : ComputableInPolyTime (fun x : EvalLaneTraceArgs =>
      ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1),
        x.2.2.2.2.2.2.2)) encEvalLaneTraceArgs e := hctx.prod hrest.snd'.snd'
  have h := TracePolyTime.comp hcase hargs
  exact h

theorem evalLaneTrace_remaining (b order width J v capacity base : ℕ)
    (payload : EvalLaneTracePayload) : Remaining (evalLaneTrace b order width J v capacity base payload) := by
  cases payload with
  | inl pair => exact phaseLaneTrace_remaining _
  | inr gate =>
    change Remaining (gateLaneTrace ((b, order, width, J, v, capacity, base), gate))
    unfold gateLaneTrace
    have hword : Remaining (fairWordTrace base (evalLaneSelectionCount gate.2)) :=
      fun history => by simp [fairWordTrace]
    exact Remaining.ite (Remaining.bind hword (fun _ => phaseLaneTrace_remaining _))
      (CommandTrace.remaining_pure _)

private theorem branch_phaseLane_rewire (p : Grid) (order width J v capacity base : ℕ)
    (terms : List (RawPointPair width × ℚ))
    (bound : phaseLaneQubits p width J v terms.length ≤ phaseLaneQubits p width J v (max 1 p.dictionaryList.length)) :
    ProgramTrace.branch (fun i : Fin (evalLaneQubits p width J v capacity) => base + i.val)
      (G.Lane.word <$> (phaseLaneProgramRaw p order width J v terms).rewire
        ((Fin.castLEEmb bound).trans (Fin.natAddEmb capacity))) =
      phaseLaneTrace (placedRawInput p.b order width J v (base + capacity) terms) := by
  let emb : Fin (phaseLaneQubits p width J v terms.length) ↪ Fin (evalLaneQubits p width J v capacity) :=
    (Fin.castLEEmb bound).trans (Fin.natAddEmb capacity)
  let w (i : Fin (evalLaneQubits p width J v capacity)) := base + i.val
  have hw : w ∘ emb = fun i : Fin (phaseLaneQubits p width J v terms.length) => base + capacity + i.val := by
    funext i
    exact (Nat.add_assoc _ _ _).symm
  change ProgramTrace.branch w (G.Lane.word <$> (phaseLaneProgramRaw p order width J v terms).rewire emb) = _
  rw [ProgramTrace.branch_map, ProgramTrace.branch_rewire, hw, ← ProgramTrace.branch_map]
  exact branch_phaseLaneProgramRaw p order width J v (base + capacity) terms

theorem branch_evalInitialLaneProgramIn (p : Grid) (order width J v capacity base : ℕ)
    (pair : RawPointPair width) :
    ProgramTrace.branch (fun i => base + i.val)
      (G.Lane.word <$> evalInitialLaneProgramIn p order width J v capacity pair) =
      evalLaneTrace p.b order width J v capacity base (.inl (rawPointPairWord pair)) := by
  exact branch_phaseLane_rewire p order width J v capacity base [(pair, 1 / 2)] _

private theorem branch_fairGateBind {b width n count : ℕ} {α : Type}
    (place : Fin n → ℕ) (wires : Fin count → Fin n) (base : ℕ)
    (hplace : ∀ i, place (wires i) = base + i.val)
    (next : QWord count → Program b width n α) (encode : α → List Bool)
    (trace : List Bool → CommandTrace (List Bool))
    (hnext : ∀ coins, ProgramTrace.branch place (encode <$> next coins) = trace (List.ofFn coins)) :
    ProgramTrace.branch place (encode <$> (fairWord wires >>= next)) =
      (fairWordTrace base count >>= trace) := by
  rw [ProgramTrace.branch_map, ProgramTrace.branch_bind', map_bind]
  simp_rw [← ProgramTrace.branch_map, hnext]
  funext history
  have h := branch_fairWord_contiguous (b := b) (width := width) place wires base hplace history
  exact congrArg (fun t : List CommandEvent × List Bool × List Bool =>
    let rest := trace t.2.1 t.2.2
    (t.1 ++ rest.1, rest.2.1, rest.2.2)) h

/-- Gate replay uses the original capped selection, the canonical dictionary coefficients
and the same loading of the Phase block after the selection register. -/
theorem branch_evalGateLaneProgramIn (p : Grid) (hp : 1 ≤ p.b)
    (order width J v capacity base : ℕ) (pairs : PairTable p (QWord width))
    (input : EvalLaneInput p) :
    ProgramTrace.branch (fun i => base + i.val)
      (G.Lane.word <$> evalGateLaneProgramIn p order width J v capacity pairs input) =
      evalLaneTrace p.b order width J v capacity base
        (.inr (List.ofFn (fun i => rawPointPairWord (pairs i)), encodeEvalLaneOperands input)) := by
  let dictionary := List.ofFn (fun i => rawPointPairWord (pairs i))
  let ctx : GateLaneContext := ((p.b, order, width, J, v, capacity, base), dictionary, encodeEvalLaneOperands input)
  let w (i : Fin (evalLaneQubits p width J v capacity)) := base + i.val
  change ProgramTrace.branch w (G.Lane.word <$> evalGateLaneProgramIn p order width J v capacity pairs input) =
    gateLaneTrace ctx
  unfold evalGateLaneProgramIn gateLaneTrace
  have hcount : evalLaneSelectionCount ctx.2.2 = input.selectionBits := evalLaneSelectionCount_eq input
  rw [hcount]
  by_cases fit : input.selectionBits ≤ capacity
  · rw [dite_eq_left fit, ite_eq_left fit]
    let wires (i : Fin input.selectionBits) : Fin (evalLaneQubits p width J v capacity) :=
      Fin.castAdd _ (Fin.castLE fit i)
    let terms (coins : QWord input.selectionBits) := List.ofFn fun i => (pairs i, input.coefficients coins i)
    let next (coins : QWord input.selectionBits) : Program p.b width (evalLaneQubits p width J v capacity) (G.Lane p) :=
      (phaseLaneProgramRaw p order width J v (terms coins)).rewire
        ((Fin.castLEEmb (phaseLaneQubits_mono p width J v (by simp [terms]))).trans (Fin.natAddEmb capacity))
    change ProgramTrace.branch w (G.Lane.word <$> (fairWord wires >>= next)) = _
    apply branch_fairGateBind w wires base (fun _ => rfl) next G.Lane.word (selectedGateLaneTrace ctx)
    intro coins
    have ht : gateTerms ctx (List.ofFn coins) =
        (terms coins).map (fun term => (rawPointPairWord term.1, term.2)) := by
      unfold gateTerms
      change dictionary.zip (gateCoefficientKernel gateMachineMasks
        (gateSelection p.b (List.ofFn coins) (encodeEvalLaneOperands input),
          dictionary.length + gatePhaseBudget p.b)) = _
      have hd : dictionary.length = p.dictionaryList.length := List.length_ofFn
      rw [hd, gatePhaseBudget_add_dictionary, Lib.GLevelledAlt.gateSelection_coefficients p hp]
      simp only [dictionary, terms, List.map_ofFn, Function.comp_def]
      apply List.ext_getElem (by simp)
      intro i hi hj
      simp
    rw [show ProgramTrace.branch w (G.Lane.word <$> next coins) =
        phaseLaneTrace (placedRawInput p.b order width J v (base + capacity) (terms coins)) from
      branch_phaseLane_rewire p order width J v capacity base (terms coins) _]
    unfold selectedGateLaneTrace
    rw [ht]
    rfl
  · rw [dite_eq_right fit, ite_eq_right fit]
    rfl

end LevelledHE.Lib.GReadAlt

end
