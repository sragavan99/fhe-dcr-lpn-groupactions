module

public import LevelledHE.Defs.G.Trial

/-! # Capped phase sampling and fusion -/

@[expose] public section

namespace LevelledHE.G

open P2

/-- The closed circular filter of `cons:g-phase`, using the numerator and denominator of
the rational coefficient `ψ_k`. The `candidate` is the running sum plus the estimate
before the fusion. -/
def phaseFilter {order : ℕ} (J : ℕ) (candidate : ZMod order) (coefficient : ℚ) : Bool :=
  let scale := order * coefficient.den
  let residue := res ((coefficient.den : ℤ) * candidate.val - (order : ℤ) * coefficient.num) scale
  decide (2 ^ 14 * J * min residue (scale - residue) ≤ scale + 2 ^ 14 * J * coefficient.den)

/-- The number of permitted trials for one nonzero term. -/
def phaseTermCap (J v : ℕ) : ℕ := 2 ^ 21 * J * (v ^ 2 + 1)

/-- The paper's bound on trials, also a bound on coherent-action calls. -/
def phaseTrialCap (J v : ℕ) : ℕ := 2 ^ 21 * J ^ 2 * (v ^ 2 + 1)

/-- The accumulator and a fresh trial block for every possible attempt of every term. -/
def phaseQubits (b width J v m : ℕ) : ℕ := 1 + m * (phaseTermCap J v * rawTrialQubits b width)

/-- A Phase on a shorter list fits in the wires reserved for a longer list. -/
theorem phaseQubits_mono (b width J v : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    phaseQubits b width J v m₁ ≤ phaseQubits b width J v m₂ :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- The retained accumulator can be addressed with the same embedding as the Phase program. -/
def phaseAccumulator (b width J v m : ℕ) : Fin (phaseQubits b width J v m) :=
  ⟨0, by unfold phaseQubits; omega⟩

/-- The bounded trials of a nonzero term. An exhausted trial stops the run, a rejected trial
leaves both sums unchanged, and a kept trial updates both sums by the measured sign. -/
def runPhaseTerm {b order width n : ℕ} (J : ℕ) (coefficient : ℚ) (accumulator : Fin n)
    (attempts : List (Program b width n (Option (ZMod order)) × {wire : Fin n // accumulator ≠ wire})) :
    ZMod order → ZMod order → Program b width n (Option (ZMod order)) :=
  attempts.foldr (fun (trial, target) later header running => do
    match ← trial with
    | none => pure none
    | some estimate =>
      if phaseFilter J (running + estimate) coefficient then
        let z ← fusionStep accumulator target.val target.property
        let change := fusionSign z estimate
        if z then later (header + change) (running + change) else pure (some (header + change))
      else later header running) (fun _ _ => pure none)

/-- `cons:g-phase`, paper-v3 g_transition.tex at 42f397fa. This program works on pairs of
well-sized point words. It exposes the header and leaves the accumulator on `phaseAccumulator`.
Failure is `none`, and terms with `ψ_k = 0` make no trials. -/
def phaseProgramRaw (b order width J v : ℕ) (terms : List (RawPointPair width × ℚ)) :
    Program b width (phaseQubits b width J v terms.length) (Option (ZMod order)) := do
  let cap := phaseTermCap J v
  let trialSize := rawTrialQubits b width
  let termSize := cap * trialSize
  let accumulator := phaseAccumulator b width J v terms.length
  Program.applyGate (.h accumulator) accumulator.isLt
  let run := (List.finRange terms.length).foldr (fun i later (header : ZMod order) => do
    let (pair, coefficient) := terms.get i
    if coefficient = 0 then later header else
      let termWires : Fin termSize ↪ Fin (terms.length * termSize) := blockWires i
      let attempts := (List.finRange cap).map fun j =>
        let localWires : Fin trialSize ↪ Fin (terms.length * termSize) := (blockWires j).trans termWires
        let wires := localWires.trans (Fin.natAddEmb 1)
        let target := wires (rawTrialWire b width)
        let distinct : accumulator ≠ target := by
          intro h
          have eq : 0 = 1 + (localWires (rawTrialWire b width)).val := congrArg Fin.val h
          omega
        ((rawTrialProgram b order width pair).rewire wires, ⟨target, distinct⟩)
      match ← runPhaseTerm J coefficient accumulator attempts header 0 with
      | none => pure none
      | some updated => later updated) (fun header => pure (some header))
  run 0

/-- Phase on the canonical encodings of the given point pairs. -/
def phaseProcedure {b : ℕ} (D : GroupAction b) (J v : ℕ) (terms : List (PointPair D.Point × ℚ)) :
    Procedure b D.pointBits (Option D.Group) :=
  let raw := terms.map fun (pair, coefficient) => (G.encodePointPair D pair, coefficient)
  ⟨_, phaseProgramRaw b D.order D.pointBits J v raw⟩

end LevelledHE.G
