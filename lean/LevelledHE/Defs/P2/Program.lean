module

public import LevelledHE.Defs.P2.Quantum

/-!
# Classically controlled quantum procedures

Paper-v2 p2_setup.tex at f625dadd, `lem:p2-implement`. A program is a finite sequence of gates,
measurements and calls to the three primitives. Continuations of measurements can depend on the
outcome. Procedure-level efficiency later certifies the classical controller on encoded inputs.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib.Encoding

/-- The only extra operations of a procedure, indexed by the input qubits, retained qubits
and number of outcome bits. The grid of a rotated measurement has size `2 ^ gridBits`. -/
inductive PrimitiveCode (κ p : ℕ) : ℕ → ℕ → ℕ → Type where
  | fourier : PrimitiveCode κ p κ κ 0
  | action : PrimitiveCode κ p (κ + p + p) (κ + p + p) 0
  | rotated (gridBits : ℕ) (angle : Fin (2 ^ gridBits)) : PrimitiveCode κ p 1 0 1

/-- A primitive command's wire list and, for rotation, its grid and angle. -/
def PrimitiveCode.command {κ p n input retained outcomes : ℕ}
    (code : PrimitiveCode κ p input retained outcomes) (wires : Fin input ↪ Fin n) : List Bool :=
  match code with
  | .fourier =>
      false :: true :: true :: encList encNat (List.ofFn fun i => (wires i).val)
  | .action =>
      true :: false :: false :: encList encNat (List.ofFn fun i => (wires i).val)
  | .rotated bits angle =>
      true :: false :: true :: encProd encNat (encProd encNat encNat)
        (bits, angle.val, (wires 0).val)

/-- A procedure on a fixed fresh register. The embedding at a primitive call lists its input
qubits in the primitive's register order. The output of a program is a classical value. -/
inductive Program (κ p n : ℕ) (α : Type) where
  | done (output : α)
  | gate (code : PaperGate) (valid : code.WellFormed n) (next : Program κ p n α)
  | measure (wire : Fin n) (next : Bool → Program κ p n α)
  | primitive {input retained outcomes : ℕ}
      (code : PrimitiveCode κ p input retained outcomes)
      (wires : Fin input ↪ Fin n) (next : QWord outcomes → Program κ p n α)

namespace Program

variable {κ p n : ℕ} {α β : Type}

/-- Sequential composition on the same register. -/
def bind (prog : Program κ p n α) (next : α → Program κ p n β) : Program κ p n β :=
  match prog with
  | .done a => next a
  | .gate code valid body => .gate code valid (bind body next)
  | .measure wire body => .measure wire (fun b => bind (body b) next)
  | .primitive code wires body => .primitive code wires (fun bits => bind (body bits) next)

instance : Monad (Program κ p n) where
  pure := .done
  bind := bind

/-- Place a program in a larger register, preserving the order of every local register. -/
def rewire {m : ℕ} (wires : Fin n ↪ Fin m) : Program κ p n α → Program κ p m α
  | .done a => .done a
  | .gate (.h i) valid next =>
      let target := wires ⟨i, valid⟩
      .gate (.h target.val) target.isLt (rewire wires next)
  | .gate (.t i) valid next =>
      let target := wires ⟨i, valid⟩
      .gate (.t target.val) target.isLt (rewire wires next)
  | .gate (.cnot i j) ⟨hi, hj, distinct⟩ next =>
      let control := wires ⟨i, hi⟩
      let target := wires ⟨j, hj⟩
      .gate (.cnot control.val target.val)
        ⟨control.isLt, target.isLt, fun h =>
          distinct (congrArg Fin.val (wires.injective (Fin.ext h)))⟩ (rewire wires next)
  | .measure wire next => .measure (wires wire) (fun b => rewire wires (next b))
  | .primitive code args next =>
      .primitive code (args.trans wires) (fun bits => rewire wires (next bits))

/-- Apply one ordinary gate. -/
def applyGate (g : PaperGate) (valid : g.WellFormed n) : Program κ p n Unit :=
  .gate g valid (.done ())

/-- Apply NOT as H, four T gates and H. -/
def flip (wire : Fin n) : Program κ p n Unit := do
  applyGate (.h wire) wire.isLt
  applyGate (.t wire) wire.isLt
  applyGate (.t wire) wire.isLt
  applyGate (.t wire) wire.isLt
  applyGate (.t wire) wire.isLt
  applyGate (.h wire) wire.isLt

/-- Measure one qubit in the computational basis. -/
def measureBit (wire : Fin n) : Program κ p n Bool :=
  .measure wire .done

/-- Draw a fair bit by applying H to a fresh wire and measuring it. -/
def fairBit (wire : Fin n) : Program κ p n Bool := do
  applyGate (.h wire) wire.isLt
  measureBit wire

/-- Measure a register one qubit at a time, in the supplied order. -/
def measureWord : {m : ℕ} → (Fin m → Fin n) → Program κ p n (QWord m)
  | 0, _ => .done Fin.elim0
  | _ + 1, wires => do
      let head ← measureBit (wires 0)
      let tail ← measureWord (fun i => wires i.succ)
      pure (Fin.cons head tail)

/-- Apply the Fourier primitive to the placed group register. -/
def applyFourier (wires : Fin κ ↪ Fin n) : Program κ p n Unit :=
  .primitive .fourier wires (fun _ => .done ())

/-- Apply the coherent action to the group, point and target registers. -/
def applyAction (wires : Fin (κ + p + p) ↪ Fin n) : Program κ p n Unit :=
  .primitive .action wires (fun _ => .done ())

/-- Apply the rotated measurement and return its outcome bit. -/
def measureRotated (gridBits : ℕ) (angle : Fin (2 ^ gridBits)) (wire : Fin n) :
    Program κ p n Bool :=
  .primitive (.rotated gridBits angle) (oneWire wire) (fun bits => .done (bits 0))

/-- The largest number of operations on any branch. With `primitivesOnly` count just calls to
the three primitives. The maximum ranges over every possible outcome at a measurement. -/
def maxOperations (primitivesOnly : Bool) : Program κ p n α → ℕ
  | .done _ => 0
  | .gate _ _ next =>
      (if primitivesOnly then 0 else 1) + maxOperations primitivesOnly next
  | .measure _ next =>
      (if primitivesOnly then 0 else 1) +
        max (maxOperations primitivesOnly (next false)) (maxOperations primitivesOnly (next true))
  | .primitive _ _ next =>
      1 + Finset.univ.sup fun bits => maxOperations primitivesOnly (next bits)

/-- A predicate of the output holds at every leaf, ranging over every possible outcome at
each measurement and primitive call. -/
def AllLeaves (property : α → Prop) : Program κ p n α → Prop
  | .done output => property output
  | .gate _ _ next => AllLeaves property next
  | .measure _ next => ∀ bit, AllLeaves property (next bit)
  | .primitive _ _ next => ∀ bits, AllLeaves property (next bits)

/-- The node reached after an operation count and the complete prefix of measured outcomes. -/
def atPrefix (prog : Program κ p n α) (step : ℕ) (outcomes : List Bool) :
    Option (Program κ p n α) :=
  match step, prog with
  | 0, node => if outcomes.isEmpty then some node else none
  | _ + 1, .done _ => none
  | step + 1, .gate _ _ next => atPrefix next step outcomes
  | step + 1, .measure _ next =>
      match outcomes with
      | [] => none
      | b :: rest => atPrefix (next b) step rest
  | step + 1, .primitive (outcomes := width) _ _ next =>
      if width ≤ outcomes.length then
        atPrefix (next (fun i => outcomes[i.val]?.getD false)) step (outcomes.drop width)
      else none

/-- Encode the command at a controller query. The initial tag denotes output, gate, measurement,
Fourier, action or rotated measurement. Wire lists are placed in the operation's logical order. -/
def command (encode : α → List Bool) (prog : Program κ p n α) (step : ℕ) (history : List Bool) :
    Option (List Bool) :=
  (prog.atPrefix step history).map fun
    | .done a => false :: false :: false :: encode a
    | .gate g _ _ => false :: false :: true :: encPaperGate g
    | .measure i _ => false :: true :: false :: encNat i.val
    | .primitive code wires _ => code.command wires

end Program

/-- A procedure allocates its qubits in the zero state and executes its program. -/
structure Procedure (κ p : ℕ) (α : Type) where
  qubits : ℕ
  program : Program κ p qubits α

end LevelledHE.P2
