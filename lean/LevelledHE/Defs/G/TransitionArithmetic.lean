module

public import LevelledHE.Defs.G.Reversible
public import LevelledHE.Defs.P2.Transition

/-! # Exact reversible arithmetic for a trial -/

@[expose] public section

namespace LevelledHE.G

open P2

namespace TransitionArithmetic

/-- Apply the exact H, T and CNOT expansion of the generated reversible commands. The bounds
test supplies the proof required by the gate syntax and depends only on the command and layout. -/
def applyReversible {b width n : ℕ} (gates : List ReversibleGate) : Program b width n Unit :=
  gates.forM fun gate =>
    if valid : gate.WellFormed n then
      gate.expand.attach.forM fun expanded =>
        Program.applyGate expanded.val (ReversibleGate.expand_wellFormed valid expanded.property)
    else pure ()

/-- XOR the disjunction of two bits into the target. -/
def orInto (x y target : ℕ) : List ReversibleGate :=
  [.cnot x target, .cnot y target, .toffoli x y target]

/-- Swap the two equal-width registers in order. -/
def swapRegisters (width first second : ℕ) : List ReversibleGate :=
  (List.range width).flatMap fun i =>
    let x := first + i
    let y := second + i
    [.cnot x y, .cnot y x, .cnot x y]

/-- The successive comparisons of low-bit prefixes with a constant. -/
def comparePrefixes (b input bound work : ℕ) : List ReversibleGate :=
  (List.range b).flatMap fun i =>
    let bit := input + i
    let prior := work + i
    let next := prior + 1
    [.flip bit] ++
      (if bound.testBit i then orInto bit prior next else [.toffoli bit prior next]) ++ [.flip bit]

/-- XOR the strict comparison into the target, then clear the work bits. -/
def xorLessThan (b input bound work target : ℕ) : List ReversibleGate :=
  if 2 ^ b ≤ bound then [.flip target] else
    let compare := comparePrefixes b input bound work
    compare ++ [.cnot (work + b) target] ++ compare.reverse

/-- The actor comparison in g_setup.tex. The footprint is the `b` actor bits,
the flag to be measured, and `b+1` clean work bits. It XORs the strict comparison into the flag. -/
def actorComparison (b order : ℕ) : ReversibleCircuit :=
  ⟨b + 1, xorLessThan b 0 order (b + 1) b⟩

/-- The successive carries of addition by a constant. -/
def carries (b input constant work : ℕ) : List ReversibleGate :=
  (List.range b).flatMap fun i =>
    let bit := input + i
    let prior := work + i
    let next := prior + 1
    if constant.testBit i then orInto bit prior next else [.toffoli bit prior next]

/-- XOR the controlled modular addition into the output, then clear all work bits. -/
def xorModularAddition (b order offset input output work : ℕ) : List ReversibleGate :=
  let cutoff := order - offset
  let wrapConstant := 2 ^ b - cutoff
  let plusCarry := work + (b + 1)
  let wrapCarry := plusCarry + (b + 1)
  let valid := wrapCarry + (b + 1)
  let below := valid + 1
  let active := below + 1
  let add := active + 1
  let wrap := add + 1
  let compute := xorLessThan b input order work valid ++ xorLessThan b input cutoff work below ++
    [.toffoli 0 valid active, .toffoli active below add,
      .flip below, .toffoli active below wrap, .flip below] ++
    carries b input offset plusCarry ++ carries b input wrapConstant wrapCarry
  let copy := (List.range b).flatMap fun i =>
    let target := output + i
    [.cnot (input + i) target, .toffoli add (plusCarry + i) target,
      .toffoli wrap (wrapCarry + i) target] ++
      (if offset.testBit i then [.cnot add target] else []) ++
      (if wrapConstant.testBit i then [.cnot wrap target] else [])
  compute ++ copy ++ compute.reverse

/-- The controlled translation in g_setup.tex. Wire zero is the control and
the next `b` wires hold the actor. The forward computation adds `−constant` modulo `order`
on the active group subspace. Swapping and using the inverse clears the destination workspace.
The other basis words are fixed and the work wires return to zero. -/
def controlledTranslation (b order constant : ℕ) : ReversibleCircuit :=
  let forward := (order - constant % order) % order
  let reverse := constant % order
  let work := 1 + 2 * b
  ⟨4 * b + 8, xorModularAddition b order forward 1 (1 + b) work ++
    swapRegisters b 1 (1 + b) ++ xorModularAddition b order reverse 1 (1 + b) work⟩

end TransitionArithmetic

end LevelledHE.G
