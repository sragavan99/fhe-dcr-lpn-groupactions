module

public import LevelledHE.Defs.G.Pairs
public import LevelledHE.Defs.G.TransitionArithmetic
public import LevelledHE.Defs.Gates

/-! # Trials and label estimation -/

@[expose] public section

namespace LevelledHE.G

open P2 TransitionArithmetic

/-- Distance to the nearest integer, calculated exactly on rational turns. -/
def rationalTurnDistance (x : ℚ) : ℚ := |x - (roundDown x : ℚ)|

/-- The largest of the signed cosine and sine means selects an axis, with the first axis on a
tie. The axes correspond to zero, one, two and three quarter turns. -/
def trialAxis (cosine sine : ℚ) : ℚ :=
  let best := ([(1 / 4, sine), (1 / 2, -cosine), (3 / 4, -sine)] : List (ℚ × ℚ)).foldl
    (fun best next => if best.2 < next.2 then next else best) (0, cosine)
  best.1

/-- Unwind the doubled axes back to position zero, choosing the first half on a tie. -/
def estimateTurns (b : ℕ) (means : Fin (b + 1) → ℚ × ℚ) : ℚ :=
  let axis := fun i => trialAxis (means i).1 (means i).2
  ((List.finRange b).reverse).foldl (fun next i =>
    let first := next / 2
    let second := first + 1 / 2
    let target := axis i.castSucc
    if rationalTurnDistance (first - target) ≤ rationalTurnDistance (second - target) then first
    else second) (axis (Fin.last b))

/-- The reconstructed label of `cons:g-trial`, reduced modulo the group order after rounding. -/
def estimateLabel (b order : ℕ) (means : Fin (b + 1) → ℚ × ℚ) : ZMod order :=
  (roundDown ((order : ℚ) * estimateTurns b means) : ZMod order)

/-- The number of scores of each type at each doubling. -/
def trialRepetitions (b : ℕ) : ℕ := 2 ^ 18 * (b + 1) ^ 2

/-- One actor preparation uses separate actor, flag and comparison work wires. -/
def actorAttemptQubits (b : ℕ) : ℕ := b + 1 + (b + 1)

/-- Prepare a word in uniform superposition, reversibly compare it to the order, and measure
the strict comparison. The proposal is retained on the first `b` wires. -/
def actorAttemptProgram (b order width : ℕ) : Program b width (actorAttemptQubits b) Bool := do
  (List.finRange b).forM fun i =>
    let wire := (Fin.castAddEmb 1).trans (Fin.castAddEmb (b + 1)) i
    Program.applyGate (.h wire) wire.isLt
  applyReversible (actorComparison b order).gates
  Program.measureBit ⟨b, by unfold actorAttemptQubits; omega⟩

/-- Reserve a fresh actor block for each proposal and stop at the first accepted one. -/
def prepareActor (b order width : ℕ) :
    Program b width (b ^ 2 * actorAttemptQubits b) (Option (Fin (b ^ 2))) :=
  (List.finRange (b ^ 2)).foldr (fun slot later => do
    let accepted ← (actorAttemptProgram b order width).rewire (blockWires slot)
    if accepted then pure (some slot) else later) (pure none)

/-- The controlled point load, coherent action, clearing of the input point, and computational
basis measurement of the target. The controller record retains this measurement. -/
def trialPointProgram (b width : ℕ) (pair : RawPointPair width) :
    Program b width (phaseRunQubits b width) Unit := do
  let trial := phaseRunWire b width
  let actionWires : Fin (b + width + width) ↪ Fin (phaseRunQubits b width) := Fin.natAddEmb 1
  let targetWires := (Fin.natAddEmb (b + width)).trans actionWires
  Program.applyGate (.h trial) trial.isLt
  writeControlledPoint pair
  Program.applyAction actionWires
  writeControlledPoint pair
  let _ ← Program.measureWord targetWires
  pure ()

/-- The test register comprises the control, group and reversible translation workspace. -/
def trialTestQubits (b : ℕ) : ℕ := 1 + b + (4 * b + 8)

/-- One Hadamard test of a negative translation. The sine test uses `S⁻¹` before the final H.
After the measurement the control is returned to zero for its next preparation in `|+⟩`. -/
def hadamardTest (b order width constant : ℕ) (sine : Bool) :
    Program b width (trialTestQubits b) Bool := do
  let control : Fin (trialTestQubits b) := ⟨0, by unfold trialTestQubits; omega⟩
  Program.applyGate (.h control) control.isLt
  applyReversible (controlledTranslation b order constant).gates
  if sine then
    (List.range 6).forM fun _ => Program.applyGate (.t control) control.isLt
  Program.applyGate (.h control) control.isLt
  let bit ← Program.measureBit control
  if bit then Program.flip control
  pure bit

/-- A Hadamard test scores `+1` at outcome zero and `−1` at outcome one. -/
def hadamardScore (bit : Bool) : ℤ := if bit then -1 else 1

/-- The sample mean of one type at one translation constant. -/
def trialMean (b order width constant : ℕ) (sine : Bool) :
    Program b width (trialTestQubits b) ℚ := do
  let total ← (List.range (trialRepetitions b)).foldlM (fun (total : ℤ) _ => do
    let outcome ← hadamardTest b order width constant sine
    pure (total + hadamardScore outcome)) 0
  pure ((total : ℚ) / trialRepetitions b)

/-- At each doubling measure the cosine and sine scores, then compute the label estimate. -/
def trialEstimateProgram (b order width : ℕ) : Program b width (trialTestQubits b) (ZMod order) := do
  let means ← (List.finRange (b + 1)).mapM fun i => do
    let constant := 2 ^ i.val % order
    let cosine ← trialMean b order width constant false
    let sine ← trialMean b order width constant true
    pure (cosine, sine)
  pure (estimateLabel b order fun i => means[i.val]?.getD (0, 0))

/-- A trial reserves the trial, group and point registers, the fresh actor proposal blocks,
and a register for the translation tests. -/
def rawTrialQubits (b width : ℕ) : ℕ :=
  phaseRunQubits b width + (b ^ 2 * actorAttemptQubits b + trialTestQubits b)

/-- The trial qubit remains on wire zero after the test outcomes select the estimate. -/
def rawTrialWire (b width : ℕ) : Fin (rawTrialQubits b width) :=
  Fin.castAdd (b ^ 2 * actorAttemptQubits b + trialTestQubits b) (phaseRunWire b width)

/-- `cons:g-trial`, paper-v3 g_transition.tex at 42f397fa ("One trial"). Move the successful
proposal into the action register. After measuring the point, move the group register to the test block.
The other wires are outside the output marginal. `none` records actor exhaustion. -/
def rawTrialProgram (b order width : ℕ) (pair : RawPointPair width) :
    Program b width (rawTrialQubits b width) (Option (ZMod order)) := do
  let core := phaseRunQubits b width
  let proposals := b ^ 2 * actorAttemptQubits b
  let tests := trialTestQubits b
  let proposalWires := (Fin.castAddEmb tests).trans (Fin.natAddEmb core)
  let testWires := (Fin.natAddEmb proposals).trans (Fin.natAddEmb core)
  let accepted ← (prepareActor b order width).rewire proposalWires
  match accepted with
  | none => pure none
  | some slot =>
    let start := proposalWires (blockWires slot ⟨0, by unfold actorAttemptQubits; omega⟩)
    applyReversible (swapRegisters b start.val 1)
    (trialPointProgram b width pair).rewire (Fin.castAddEmb (proposals + tests))
    applyReversible (swapRegisters b 1 (core + proposals + 1))
    some <$> (trialEstimateProgram b order width).rewire testWires

/-- One trial on canonically encoded points. -/
def rawTrialProcedure {b : ℕ} (D : GroupAction b) (pair : PointPair D.Point) :
    Procedure b D.pointBits (Option D.Group) :=
  ⟨rawTrialQubits b D.pointBits, rawTrialProgram b D.order D.pointBits (G.encodePointPair D pair)⟩

end LevelledHE.G
