module

public import LevelledHE.Defs.P2.Transition
public import LevelledHE.Defs.P2.TransitionCoefficients

/-!
# One gate lane with outcome-dependent selections

Paper-v2 p2_levelled.tex and p2_cycle.tex at f625dadd, `cons:p2-levelled` and
`cons:p2-closed`. Each vote uses its own fair-coin measurements and passes its selected
dictionary pairs, in order, to the shared lane procedure.
-/

@[expose] public section

namespace LevelledHE.P2

/-- The operands used for one lane of an identity or NAND gate. -/
inductive GateLaneInput (p : Params) where
  | identity (lanes : List (Lane p))
  | nand (left right : List (Lane p))

/-- There are 201 independent choices per bundle, implemented by uniform bits on the
power-of-two lengths used by the scheme. -/
def GateLaneInput.selectionBits {p : Params} : GateLaneInput p → ℕ
  | .identity lanes => 201 * Nat.log2 lanes.length
  | .nand left right => 201 * Nat.log2 left.length + 201 * Nat.log2 right.length

/-- Split the measured word into 201 consecutive index words. Selection is with replacement.
The default makes the rule total at unsupported bundle lengths. -/
def selectVoteLanes {p : Params} (table : AngleTable p) (lanes : List (Lane p))
    (coins : QWord (201 * Nat.log2 lanes.length)) : Fin 201 → Lane p :=
  fun i =>
    let index : QWord (Nat.log2 lanes.length) := fun j => coins (finProdFinEquiv (i, j))
    lanes[(wordNat index)]?.getD (defaultLane table)

/-- The selected lanes that determine the dictionary coefficients for a gate lane. -/
def GateLaneInput.vote {p : Params} (table : AngleTable p) :
    (input : GateLaneInput p) → QWord input.selectionBits → LaneVoteInput p
  | .identity lanes, coins => .identity (selectVoteLanes table lanes coins)
  | .nand left right, coins =>
    let (leftCoins, rightCoins) := splitWord (201 * Nat.log2 left.length)
      (201 * Nat.log2 right.length) coins
    .nand (selectVoteLanes table left leftCoins) (selectVoteLanes table right rightCoins)

/-- A slot reserves room for its selection bits and a call to Lane on the entire dictionary
or on the one pair of an initial gate. -/
def gateLaneQubits (p : Params) (b pointBits selectionCapacity : ℕ) : ℕ :=
  selectionCapacity + laneQubitsRaw p b pointBits (max 1 p.dictionaryList.length)

/-- Upper bound for gates, measurements and primitive calls in one gate lane. A phase attempt
uses at most fourteen point-loading gates per point bit, one H, both measured registers and
three primitives. Fusion uses a CNOT and measurement per accepted pair. -/
def gateLaneOperationBound (p : Params) (b pointBits selectionCapacity : ℕ) : ℕ :=
  2 * selectionCapacity +
    max 1 p.dictionaryList.length * (p.phaseCap * (15 * pointBits + b + 4) + 2) +
    2 * (p.qBits + p.d * replicaBits p) + 2

/-- Draw the selections, compute the dictionary coefficients, then run Lane in the disjoint
register after the selection wires. The dictionary bounds the selected pair list. -/
def gateLaneProcedure (p : Params) (b order pointBits : ℕ)
    (pairs : PairTable p (QWord pointBits)) (table : AngleTable p) (input : GateLaneInput p) :
    Procedure b pointBits (Lane p) :=
  let selectionBits := input.selectionBits
  ⟨gateLaneQubits p b pointBits selectionBits, do
    let coins ← fairWord fun i : Fin selectionBits => Fin.castAdd _ i
    let coefficients := dictionaryCoefficients p (input.vote table coins)
    let selected := selectActionPairs p coefficients pairs
    let proc := laneProcedureRaw p b order pointBits selected table
    let bound : proc.qubits ≤ laneQubitsRaw p b pointBits (max 1 p.dictionaryList.length) :=
      laneQubitsRaw_mono p b pointBits
        (le_trans (selectActionPairs_length_le p coefficients pairs)
          (Nat.le_max_right 1 p.dictionaryList.length))
    proc.program.rewire ((Fin.castLEEmb bound).trans (Fin.natAddEmb selectionBits))⟩

/-- Place a gate lane in a slot sized before the operand bundles are available. The slot's coin
capacity bounds the sizes of both operand-index words in the construction. -/
def gateLaneProgramIn (p : Params) (b order pointBits selectionCapacity : ℕ)
    (pairs : PairTable p (QWord pointBits)) (table : AngleTable p) (input : GateLaneInput p) :
    Program b pointBits (gateLaneQubits p b pointBits selectionCapacity) (Lane p) :=
  if fit : input.selectionBits ≤ selectionCapacity then
    let proc := gateLaneProcedure p b order pointBits pairs table input
    proc.program.rewire (Fin.castLEEmb (Nat.add_le_add_right fit _))
  else pure (defaultLane table)

/-- Place an initial lane, which takes its single fresh pair directly, in a gate lane slot. -/
def initialLaneProgramIn (p : Params) (b order pointBits selectionCapacity : ℕ)
    (pair : RawPointPair pointBits) (table : AngleTable p) :
    Program b pointBits (gateLaneQubits p b pointBits selectionCapacity) (Lane p) :=
  let proc := laneProcedureRaw p b order pointBits [pair] table
  let bound : proc.qubits ≤ laneQubitsRaw p b pointBits (max 1 p.dictionaryList.length) :=
    laneQubitsRaw_mono p b pointBits (Nat.le_max_left 1 p.dictionaryList.length)
  proc.program.rewire ((Fin.castLEEmb bound).trans (Fin.natAddEmb selectionCapacity))

end LevelledHE.P2

end
