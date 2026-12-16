module

public import LevelledHE.Defs.P2.ClosedKeys
public import LevelledHE.Defs.P2.ClosedLane
public import LevelledHE.Defs.P2.Scheme
public import CslibFrontier.Computability.Circuit.WireNumber

/-!
# The closed evaluator

Paper-v2 p2_cycle.tex at f625dadd, `cons:p2-closed`. The evaluator walks the output cone
in program order and allocates a disjoint register for each lane. Its classical control
reads operands and chooses each new lane's pairs from previous outcomes.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib.Circuits

/-- Find the wires on which the output depends by marking the arguments of each marked gate,
in reverse topological order. -/
def closedOutputCone (C : BooleanCircuit) : Finset (Wire C.1 C.2.size) :=
  (List.finRange C.2.size).reverse.foldl (fun cone g =>
    if Wire.gate g ∈ cone then
      let line := C.2.program.lines g
      insert (line.wires 0) (insert (line.wires 1) cone)
    else cone) {C.2.outputs 0}

/-- An internal gate is either an initial conversion from a fresh ciphertext or a NAND gate.
The indices name original circuit wires, with inputs numbered first. -/
inductive ClosedInternalGate (pointBits : ℕ) where
  | initial (wire : ℕ) (pair : RawPointPair pointBits)
  | nand (wire left right : ℕ)

/-- The internal schedule uses an initial gate for each relevant fresh input, then the
relevant NAND gates in circuit order. An evaluated input already supplies its bundle. -/
def closedInternalGates {p : Params} {pointBits : ℕ} (C : BooleanCircuit)
    (input : Fin C.1 → ClosedCiphertext p pointBits) : List (ClosedInternalGate pointBits) :=
  let cone := closedOutputCone C
  let initial := (List.finRange C.1).filterMap fun i =>
    if Wire.input i ∈ cone then
      match input i with
      | .fresh pair => some (.initial i.val pair)
      | .evaluated _ => none
    else none
  let gates := (List.finRange C.2.size).filterMap fun g =>
    if Wire.gate g ∈ cone then
      let line := C.2.program.lines g
      some (.nand (C.1 + g.val) (line.wires 0).toNat (line.wires 1).toNat)
    else none
  initial ++ gates

/-- `L_σ` uses the number of evaluation gates including the appended output identity. -/
def closedGateLaneIndex (stages : ℕ) : ℕ := Nat.clog 2 (stages + 1)

/-- An internal bundle has `ν_(L_σ)` lanes, and the appended gate and evaluated inputs use `ν`. -/
def closedLaneCapacity (p : Params) (stages : ℕ) : ℕ :=
  max p.nu (p.nuL (closedGateLaneIndex stages))

/-- Budget for 201 selections from each of two operands. -/
def closedSelectionCapacity (p : Params) (stages : ℕ) : ℕ :=
  402 * Nat.log2 (closedLaneCapacity p stages)

/-- Allocate and place each lane of a gate in its own slot of the common register. -/
def closedBundleProgram (p : Params) (b pointBits stages capacity selectionCapacity : ℕ)
    (stage : Fin stages) (count : ℕ) (fits : count ≤ capacity)
    (lane : Program b pointBits (gateLaneQubits p b pointBits selectionCapacity) (Lane p)) :
    Program b pointBits (stages * capacity * gateLaneQubits p b pointBits selectionCapacity)
      (List (Lane p)) :=
  (List.finRange count).mapM fun i =>
    lane.rewire (blockWires (finProdFinEquiv (stage, Fin.castLE fits i)))

/-- Execute the internal schedule and then the appended identity. Invalid ciphertext shapes
become fresh pairs consisting of two copies of the origin. The point words themselves pass
through the program without a membership test. -/
def closedEvalCircuit (p : Params) (order pointBits : ℕ)
    (evk : ClosedEvalKey p pointBits) (C : BooleanCircuit) (ciphertexts : List (List Bool)) :
    Procedure p.kappa pointBits (List Bool) :=
  let input : Fin C.1 → ClosedCiphertext p pointBits := fun i =>
    (decodeClosedCiphertext p pointBits (ciphertexts[i.val]?.getD [])).getD
      (.fresh (evk.origin, evk.origin))
  let gates := closedInternalGates C input
  let stages := gates.length + 1
  let internalCount := p.nuL (closedGateLaneIndex stages)
  let capacity := closedLaneCapacity p stages
  let selections := closedSelectionCapacity p stages
  let initialBundles : ℕ → List (Lane p) := fun wire =>
    if h : wire < C.1 then
      match input ⟨wire, h⟩ with
      | .fresh _ => []
      | .evaluated bundle => bundle
    else []
  ⟨stages * capacity * gateLaneQubits p p.kappa pointBits selections, do
    let bundles ← (List.finRange gates.length).foldlM (init := initialBundles) fun bundles i => do
      let (wire, lane) :=
        match gates.get i with
        | .initial wire pair =>
          (wire, initialLaneProgramIn p p.kappa order pointBits selections pair evk.table)
        | .nand wire left right =>
          (wire, gateLaneProgramIn p p.kappa order pointBits selections evk.pairs evk.table
            (.nand (bundles left) (bundles right)))
      let bundle ← closedBundleProgram p p.kappa pointBits stages capacity selections
        i.castSucc internalCount (Nat.le_max_right _ _) lane
      pure (Function.update bundles wire bundle)
    let lane := gateLaneProgramIn p p.kappa order pointBits selections evk.pairs evk.table
      (.identity (bundles (C.2.outputs 0).toNat))
    let bundle ← closedBundleProgram p p.kappa pointBits stages capacity selections
      (Fin.last gates.length) p.nu (Nat.le_max_left _ _) lane
    pure (closedBundleWord bundle)⟩

/-- On the ordinary branch, wrong circuit arity or malformed circuit and evaluation-key words
give the fixed-width evaluated fallback. -/
def closedEvalOrdinary (p : Params) (order pointBits : ℕ) (evk : List Bool)
    (C : Option BooleanCircuit) (ciphertexts : List (List Bool)) :
    Procedure p.kappa pointBits (List Bool) :=
  match C, decodeClosedEvalKey p pointBits evk with
  | some C, some key =>
    if C.1 = ciphertexts.length then closedEvalCircuit p order pointBits key C ciphertexts
    else ⟨0, .done (closedEvalFallback p)⟩
  | _, _ => ⟨0, .done (closedEvalFallback p)⟩

/-- The evaluator at the point-register width of the designated description. Its raw builder
reads the order and point width from the supplied `pp`. A description of the wrong width
uses the fallback on the designated register type. -/
def closedEval (p : Params) (pointBits : ℕ) (pp evk : List Bool) (C : Option BooleanCircuit)
    (ciphertexts : List (List Bool)) : Procedure p.kappa pointBits (List Bool) :=
  if SetupTests p then
    match decodeActionDescription p.kappa pp with
    | none => ⟨0, .done (closedEvalFallback p)⟩
    | some desc =>
      let raw := closedEvalOrdinary p desc.order desc.pointBits evk C ciphertexts
      if width : desc.pointBits = pointBits then width ▸ raw
      else ⟨raw.qubits, .done (closedEvalFallback p)⟩
  else
    let bit :=
      match C with
      | some circuit =>
        if circuit.1 = ciphertexts.length then
          circuit.eval fun i => readClearBit (ciphertexts[i.val]?.getD [])
        else false
      | none => false
    ⟨0, .done [bit]⟩

/-- Reserve slots for at most one internal gate per original wire and the appended identity. -/
def closedEvalQubitBound (p : Params) (pointBits circuitSize : ℕ) : ℕ :=
  let stages := circuitSize + 1
  stages * closedLaneCapacity p stages *
    gateLaneQubits p p.kappa pointBits (closedSelectionCapacity p stages)

/-- Count gates, measurements and primitive calls over the allocated lane slots. -/
def closedEvalOperationBound (p : Params) (pointBits circuitSize : ℕ) : ℕ :=
  let stages := circuitSize + 1
  stages * closedLaneCapacity p stages *
    gateLaneOperationBound p p.kappa pointBits (closedSelectionCapacity p stages)

end LevelledHE.P2

end
