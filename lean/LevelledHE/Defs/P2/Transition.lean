module

public import LevelledHE.Defs.P2.TransitionData
public import LevelledHE.Defs.P2.Procedures

/-!
# A lane with the exact quantum operations of Part II

Paper-v2 p2_transition.tex at f625dadd, `cons:p2-lane`. Each attempt has a fresh register
containing its output qubit, Fourier register, point register and action target. The measurement
record retains both measured registers on every attempt, including unsuccessful attempts.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib.Quantum

/-- The placement of a consecutive fresh block within a register of equal-width blocks. -/
def blockWires {blocks size : ℕ} (slot : Fin blocks) : Fin size ↪ Fin (blocks * size) :=
  ⟨fun i => finProdFinEquiv (slot, i), fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩

/-- Exact framing is a proof obligation of the fill used by the bundle and closed proofs.
Running an exact subprogram on placed wires with an independent outside register keeps that
register in tensor product on each branch. The local input can be fresh zeros or a prepared
product of phase states. Placement also preserves the supported-call condition used for the
per-lane transfer. -/
noncomputable def Program.RunExactRewireTensor : Prop :=
  ∀ {b n total : ℕ} {α : Type} (D : GroupAction b) (prog : Program b D.pointBits n α)
    (wires : Fin n ↪ Fin total) (localState : Density (QWord n))
    (outside : Density (OutsideWires wires)),
    let joint := (localState.tensor outside).reindex (splitEquiv wires)
    (prog.rewire wires).runExact D joint = (prog.runExact D localState).map
      (fun (record, output, state) => (record, output, (state.tensor outside).reindex (splitEquiv wires))) ∧
    ((prog.rewire wires).SupportedCalls D joint ↔ prog.SupportedCalls D localState)

/-- One phase qubit followed by the group, point and action target. -/
def phaseRunQubits (κ width : ℕ) : ℕ := 1 + (κ + width + width)

/-- The retained phase qubit is the first wire in an attempt. -/
def phaseRunWire (κ width : ℕ) : Fin (phaseRunQubits κ width) := ⟨0, by
  unfold phaseRunQubits
  omega⟩

/-- Write the first or second known point word controlled by the phase qubit. Applying these
same gates a second time clears the point register. -/
def writeControlledPoint {κ width : ℕ} (pair : RawPointPair width) :
    Program κ width (phaseRunQubits κ width) Unit :=
  let control := phaseRunWire κ width
  let pointWires : Fin width ↪ Fin (phaseRunQubits κ width) :=
    (Fin.natAddEmb κ).trans ((Fin.castAddEmb width).trans (Fin.natAddEmb 1))
  (List.finRange width).forM fun j => do
    let target := pointWires j
    if pair.1 j then Program.flip target
    if pair.1 j ^^ pair.2 j then
      Program.applyGate (.cnot control target) ⟨control.isLt, target.isLt, by
        change 0 ≠ 1 + (κ + j.val)
        omega⟩

/-- A phase-sampling attempt on two well-sized words. The output includes the measured action
target and the negative of the Fourier outcome as a group element. -/
def phaseRunProgram (κ order width : ℕ) (pair : RawPointPair width) :
    Program κ width (phaseRunQubits κ width) (QWord width × ZMod order) := do
  let output := phaseRunWire κ width
  let actionWires : Fin (κ + width + width) ↪ Fin (phaseRunQubits κ width) := Fin.natAddEmb 1
  let groupWires : Fin κ ↪ Fin (phaseRunQubits κ width) :=
    (Fin.castAddEmb width).trans ((Fin.castAddEmb width).trans actionWires)
  let targetWires : Fin width ↪ Fin (phaseRunQubits κ width) :=
    (Fin.natAddEmb (κ + width)).trans actionWires
  Program.applyGate (.h output) output.isLt
  Program.applyFourier groupWires
  writeControlledPoint pair
  Program.applyAction actionWires
  writeControlledPoint pair
  let discarded ← Program.measureWord targetWires
  Program.applyFourier groupWires
  let fourier ← Program.measureWord groupWires
  pure (discarded, -(wordNat fourier : ZMod order))

/-- Run one attempt from a fresh register on canonical points. -/
def phaseRunProcedure {κ : ℕ} (D : GroupAction κ) (pair : PointPair D.Point) :
    Procedure κ D.pointBits (QWord D.pointBits × D.Group) :=
  ⟨phaseRunQubits κ D.pointBits, phaseRunProgram κ D.order D.pointBits (encodePointPair D pair)⟩

/-- A group element gives a phase in turns through its least representative. -/
noncomputable def groupTurns {order : ℕ} (a : ZMod order) : ℝ := (a.val : ℝ) / (order : ℝ)

/-- The paper's circular window around one half. -/
def InPhaseWindow {order : ℕ} (w : ℝ) (ξ : ZMod order) : Prop :=
  distToInt (groupTurns ξ - 1 / 2) ≤ w

/-- The window test at `Params.window`, using integer representatives of the frequency.
For a positive order, the deviation from half is in `[-1/2, 1/2]`, so clearing denominators
gives this comparison. -/
def laneWindowAccept (p : Params) {order : ℕ} (ξ : ZMod order) : Bool :=
  decide ((2 * (ξ.val : ℤ) - (order : ℤ)).natAbs * (10 ^ 4 * p.J) ≤ 2 * order)

/-- Capped phase sampling on the supplied pair. The successful output gives the slot of the
retained qubit and its frequency. Every earlier slot is separate from the retained qubit. -/
def phaseSamplingProgram (κ order width cap : ℕ) (accept : ZMod order → Bool)
    (pair : RawPointPair width) :
    Program κ width (cap * phaseRunQubits κ width) (Option (Fin cap × ZMod order)) :=
  (List.finRange cap).foldr (fun slot next => do
    let (_, frequency) ← (phaseRunProgram κ order width pair).rewire (blockWires slot)
    if accept frequency then pure (some (slot, frequency)) else next) (pure none)

/-- Capped phase sampling with the specified real window and canonical points. -/
noncomputable def phaseSamplingProcedure {κ : ℕ} (D : GroupAction κ) (w : ℝ) (cap : ℕ)
    (pair : PointPair D.Point) :
    Procedure κ D.pointBits (Option (Fin cap × D.Group)) := by
  classical
  exact ⟨cap * phaseRunQubits κ D.pointBits,
    phaseSamplingProgram κ D.order D.pointBits cap (fun ξ => decide (InPhaseWindow w ξ))
      (encodePointPair D pair)⟩

/-- Locate the retained qubit in its attempt slot. -/
def sampleWire {κ width cap : ℕ} (slot : Fin cap) : Fin (cap * phaseRunQubits κ width) :=
  blockWires slot (phaseRunWire κ width)

/-- The exact plus equatorial state written as a normalized density matrix. -/
noncomputable def equatorialDensity (φ : ℝ) : Density (QWord 1) :=
  ⟨pureState (equatorial φ false), isDensityMatrix_pureState (by simp [equatorial, norm_ket])⟩

/-- The indicated qubit is in the plus equatorial state and is in tensor product with every
other qubit of the register. The assertion is on the conditional density matrix of a branch. -/
noncomputable def WireHasPhase {n : ℕ} (wire : Fin n) (φ : ℝ) (ρ : Density (QWord n)) : Prop := by
  classical
  exact ∃ rest : Density (OutsideWires (oneWire wire)),
    ρ.reindex (splitEquiv (oneWire wire)).symm = (equatorialDensity φ).tensor rest

/-- A fusion step is one CNOT followed by measuring its target. -/
def fusionStep {κ width n : ℕ} (control target : Fin n) (distinct : control ≠ target) :
    Program κ width n Bool := do
  Program.applyGate (.cnot control target) ⟨control.isLt, target.isLt,
    fun eq => distinct (Fin.ext eq)⟩
  Program.measureBit target

/-- A fusion outcome selects addition at `0` and subtraction at `1`. -/
def fusionSign {α : Type} [Neg α] (outcome : Bool) (value : α) : α :=
  if outcome then -value else value

/-- Initialize the accumulator in `|+⟩` and fuse all supplied qubits in order, keeping the
updated frequency. Measurement outcomes are recorded by the program semantics. -/
def fusePhases {κ width n order : ℕ} (accumulator : Fin n)
    (inputs : List (ZMod order × {q : Fin n // accumulator ≠ q})) : Program κ width n (ZMod order) := do
  Program.applyGate (.h accumulator) accumulator.isLt
  inputs.foldlM (fun frequency (ξ, q) => do
    let z ← fusionStep accumulator q.val q.property
    pure (frequency + fusionSign z ξ)) 0

/-- A fresh accumulator tensored with one specified equatorial state per input qubit. -/
noncomputable def fusionInput : {m : ℕ} → (Fin m → ℝ) → Density (QWord (1 + m))
  | 0, _ => Density.basis (fun _ => false)
  | m + 1, phases =>
    ((fusionInput (fun i : Fin m => phases i.castSucc)).tensor
      (equatorialDensity (phases (Fin.last m)))).reindex (splitWord (1 + m) 1)

/-- Fusion on a standalone register, with the accumulator first. -/
def fusionProgram (κ width order m : ℕ) (frequencies : Fin m → ZMod order) :
    Program κ width (1 + m) (ZMod order) :=
  let accumulator : Fin (1 + m) := ⟨0, by omega⟩
  fusePhases accumulator (List.ofFn fun i => (frequencies i, ⟨Fin.natAdd 1 i, by
    intro h
    have eq : 0 = 1 + i.val := congrArg Fin.val h
    omega⟩))

/-- The fair bits for a word, in the same order as its wires. These are physical H gates and
computational measurements, so their outcomes are included in the full history. -/
def fairWord {κ width n : ℕ} : {m : ℕ} → (Fin m → Fin n) → Program κ width n (QWord m)
  | 0, _ => pure Fin.elim0
  | _ + 1, wires => do
    let first ← Program.fairBit (wires 0)
    let rest ← fairWord (fun i => wires i.succ)
    pure (Fin.cons first rest)

/-- The number of fair bits specifying a replica of a cell. -/
def replicaBits (p : Params) : ℕ := Nat.clog 2 (2 ^ 20 * p.d ^ 2 * (p.v ^ 2 + 1))

/-- Extract the radix-`2^w` digit `ξ̄_i` from the least representative of the fused frequency.
Its contribution to the representative is `ξ̄_i·2^(wi)`. -/
def frequencyDigit (p : Params) {order : ℕ} (frequency : ZMod order) (i : Fin p.d) : Fin (2 ^ p.w) :=
  ⟨(frequency.val / 2 ^ (p.w * i.val)) % (2 ^ p.w), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- The number of allocated Lane qubits: one accumulator, blocks for each possible attempt,
then the angle and replica coin qubits. -/
def laneQubitsRaw (p : Params) (b width m : ℕ) : ℕ :=
  (1 + m * (p.phaseCap * phaseRunQubits b width)) + (p.qBits + p.d * replicaBits p)

/-- The placement bound for a lane within a reserved block sized for a longer pair list. -/
theorem laneQubitsRaw_mono (p : Params) (b width : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    laneQubitsRaw p b width m₁ ≤ laneQubitsRaw p b width m₂ :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) _

/-- Lane on well-sized point words, including words outside the point subspace. It stops at
the first exhausted sampler, and on success measures at the chosen grid angle and copies the
selected records. The exact primitive interpretation is supplied separately by `GroupAction`. -/
def laneProcedureRaw (p : Params) (b order width : ℕ) (pairs : List (RawPointPair width))
    (table : AngleTable p) : Procedure b width (Lane p) :=
  let attempts := p.phaseCap * phaseRunQubits b width
  let pairQubits := pairs.length * attempts
  let coinQubits := p.qBits + p.d * replicaBits p
  let pairWires : Fin pairQubits ↪ Fin (laneQubitsRaw p b width pairs.length) :=
    (Fin.natAddEmb 1).trans (Fin.castAddEmb coinQubits)
  let coinWires : Fin coinQubits ↪ Fin (laneQubitsRaw p b width pairs.length) :=
    Fin.natAddEmb (1 + pairQubits)
  let accumulator : Fin (laneQubitsRaw p b width pairs.length) := ⟨0, by
    unfold laneQubitsRaw
    omega⟩
  ⟨laneQubitsRaw p b width pairs.length, do
    let samples ← (List.finRange pairs.length).foldr (fun j next => do
      let slotWires := (blockWires j : Fin attempts ↪ Fin pairQubits).trans pairWires
      let sampled ← (phaseSamplingProgram b order width p.phaseCap (laneWindowAccept p)
        (pairs.get j)).rewire slotWires
      match sampled with
      | none => pure none
      | some (slot, ξ) =>
        let target := slotWires (sampleWire slot)
        let separated : accumulator ≠ target := by
          intro h
          have eq : 0 = 1 + (blockWires j (sampleWire slot) : Fin pairQubits).val := congrArg Fin.val h
          omega
        let later ← next
        pure (later.map fun inputs => (ξ, ⟨target, separated⟩) :: inputs))
      (pure (some ([] : List (ZMod order × {q // accumulator ≠ q}))))
    match samples with
    | none => pure (defaultLane table)
    | some inputs =>
      let frequency ← fusePhases accumulator inputs
      let angleWord ← fairWord (fun j : Fin p.qBits => coinWires (Fin.castAdd _ j))
      let angle : Fin p.q := ⟨wordNat angleWord % p.q, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      let outcome ← Program.measureRotated p.qBits angle accumulator
      let replicaWord ← fairWord (fun j : Fin (p.d * replicaBits p) => coinWires (Fin.natAdd p.qBits j))
      let records : Fin p.d → AngleRecord p := fun i =>
        let word : QWord (replicaBits p) := fun j => replicaWord (finProdFinEquiv (i, j))
        let replica : Fin p.c := ⟨wordNat word % p.c, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        table i (frequencyDigit p frequency i) replica
      pure ⟨angle, outcome, records⟩⟩

/-- Lane on canonical points, with the same procedure as for their point words. -/
def laneProcedure (p : Params) {b : ℕ} (D : GroupAction b) (pairs : List (PointPair D.Point))
    (table : AngleTable p) : Procedure b D.pointBits (Lane p) :=
  laneProcedureRaw p b D.order D.pointBits (pairs.map (encodePointPair D)) table

/-- The primitive-call bound in `cons:p2-lane` for at most `J` input pairs. -/
def lanePrimitiveBound (p : Params) : ℕ := 3 * p.J * p.phaseCap + 1

end LevelledHE.P2

end
