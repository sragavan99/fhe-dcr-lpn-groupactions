module

public import LevelledHE.Defs.G.Lane
public import LevelledHE.Defs.G.Transition

/-! # Forming a lane from a phase and its header -/

@[expose] public section

namespace LevelledHE.G

open P2

/-- The fresh fair bits reserved for the capped draw of one table entry. -/
def laneDrawQubits (b prime : ℕ) : ℕ := b ^ 2 * Nat.clog 2 prime

/-- Draw one residue by capped rejection, keeping the first acceptable proposal. -/
def laneDrawProgram (b width prime : ℕ) :
    P2.Program b width (laneDrawQubits b prime) (Option ℕ) :=
  (List.finRange (b ^ 2)).foldr (fun slot later => do
    let bits ← fairWord (blockWires (size := Nat.clog 2 prime) slot)
    let draw := wordNat bits
    if draw < prime then pure (some draw) else later) (pure none)

/-- Independent draws for the rows of one prime's table, stopping on exhaustion. -/
def laneTableProgram (b width prime : ℕ) :
    P2.Program b width (prime * laneDrawQubits b prime) (Option (List ℕ)) :=
  (List.finRange prime).foldr (fun row later => do
    match ← (laneDrawProgram b width prime).rewire (blockWires row) with
    | none => pure none
    | some draw => Option.map (draw :: ·) <$> later) (pure (some []))

/-- One fresh draw block for each entry of each table, in the public prime order. -/
def laneTablesQubits (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | prime :: rest => prime * laneDrawQubits b prime + laneTablesQubits b rest

/-- Draw the residues for all the tables, using disjoint blocks for distinct entries. -/
def laneTablesProgram (b width : ℕ) : (primes : List ℕ) →
    P2.Program b width (laneTablesQubits b primes) (Option (List (List ℕ)))
  | [] => pure (some [])
  | prime :: rest => do
    let first ← (laneTableProgram b width prime).rewire (Fin.castAddEmb (laneTablesQubits b rest))
    match first with
    | none => pure none
    | some draws =>
      Option.map (draws :: ·) <$>
        (laneTablesProgram b width rest).rewire (Fin.natAddEmb (prime * laneDrawQubits b prime))

/-- Apply `S⁻ᶿ`, then Hadamard, and measure the designated wire in the computational basis. -/
def quarterTurnMeasurement {b width n : ℕ} (theta : Fin 4) (wire : Fin n) :
    P2.Program b width n Bool := do
  (List.range (6 * theta.val % 8)).forM fun _ => P2.Program.applyGate (.t wire) wire.isLt
  P2.Program.applyGate (.h wire) wire.isLt
  P2.Program.measureBit wire

/-- The fair table draws and the two uniform angle bits. -/
def laneCoinQubits (p : Grid) : ℕ := laneTablesQubits p.b p.primes + 2

/-- Form a lane with fresh coin wires disjoint from the supplied accumulator. -/
def completeLane (p : Grid) {width n : ℕ} (order header : ℕ) (accumulator : Fin n)
    (coinWires : Fin (laneCoinQubits p) ↪ Fin n) : P2.Program p.b width n (Lane p) := do
  let tables := laneTablesQubits p.b p.primes
  let draws ← (laneTablesProgram p.b width p.primes).rewire ((Fin.castAddEmb 2).trans coinWires)
  match draws with
  | none => pure (zeroLane p)
  | some rows =>
    let bits ← fairWord ((Fin.natAddEmb tables).trans coinWires : Fin 2 ↪ Fin n)
    let theta : Fin 4 := ⟨wordNat bits % 4, Nat.mod_lt _ (by decide)⟩
    let outcome ← quarterTurnMeasurement theta accumulator
    pure {
      theta, outcome
      weights := laneWeights p order header
      tables := fun k y => laneTableEntry p k y ((rows[k.val]?.getD [])[y.val]?.getD 0) }

/-- Standalone lane formation with the phase qubit first and the coin wires fresh. -/
def formLaneProgram (p : Grid) (order width header : ℕ) :
    P2.Program p.b width (1 + laneCoinQubits p) (Lane p) :=
  completeLane p order header ⟨0, by omega⟩ (Fin.natAddEmb 1)

/-- The phase register followed by the fresh table and angle wires. -/
def phaseLaneQubits (p : Grid) (width J v m : ℕ) : ℕ :=
  phaseQubits p.b width J v m + laneCoinQubits p

/-- A Phase lane on fewer terms fits in a block reserved for more terms. -/
theorem phaseLaneQubits_mono (p : Grid) (width J v : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    phaseLaneQubits p width J v m₁ ≤ phaseLaneQubits p width J v m₂ :=
  Nat.add_le_add_right (phaseQubits_mono p.b width J v h) _

/-- Run Phase, read its retained accumulator, and output the zero lane if Phase fails. -/
def phaseLaneProgramRaw (p : Grid) (order width J v : ℕ) (terms : List (RawPointPair width × ℚ)) :
    P2.Program p.b width (phaseLaneQubits p width J v terms.length) (Lane p) := do
  let phaseWires := Fin.castAddEmb (laneCoinQubits p)
  let header ← (phaseProgramRaw p.b order width J v terms).rewire phaseWires
  match header with
  | none => pure (zeroLane p)
  | some header =>
    completeLane p order header.val (phaseWires (phaseAccumulator p.b width J v terms.length))
      (Fin.natAddEmb (phaseQubits p.b width J v terms.length))

/-- Phase-to-lane composition on the canonical encodings of the given pairs. -/
def phaseLaneProcedure (p : Grid) (D : GroupAction p.b) (J v : ℕ)
    (terms : List (PointPair D.Point × ℚ)) : Procedure p.b D.pointBits (Lane p) :=
  let raw := terms.map fun (pair, coefficient) => (G.encodePointPair D pair, coefficient)
  ⟨_, phaseLaneProgramRaw p D.order D.pointBits J v raw⟩

end LevelledHE.G
