module

public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Circuits with levels

`def:slot`, paper-v2 p1_gates.tex at f8b6d4a6. Level zero holds the inputs. A gate at each later
level is a NAND, an identity or a constant, with operand positions referring to the previous
level. The gate count is `size`. `WellFormed` checks the operand positions at any top width.
`LeveledCircuit.Computes` requires the paper's single output wire at the top level, and
`lem:one-lane` and `lem:recurrence` each state that width separately.
-/

@[expose] public section

namespace LevelledHE

/-- A gate at level `h + 1` of a circuit with levels, reading wires of level `h` by position:
the NAND of two wires, the identity of one wire, or a constant bit. -/
inductive LevelGate where
  /-- `NAND(wire i, wire j)` of the level below. -/
  | nand (i j : ℕ)
  /-- The identity of wire `i` of the level below. -/
  | id (i : ℕ)
  /-- The constant bit `b`. -/
  | const (b : Bool)
  deriving DecidableEq

/-- **A circuit with levels**: `inputs` wires at level `0`, and for `h < layers.length` the list of
gates at level `h + 1`. Its number of levels is `layers.length`. -/
structure LeveledCircuit where
  /-- The number of input wires (level `0`). -/
  inputs : ℕ
  /-- The gates of levels `1, 2, …`, level by level. -/
  layers : List (List LevelGate)

namespace LevelGate

/-- The wires of the level below that a gate reads. -/
def reads : LevelGate → List ℕ
  | nand i j => [i, j]
  | id i => [i]
  | const _ => []

/-- The value of a gate on the values of the level below. -/
def eval (below : List Bool) : LevelGate → Bool
  | nand i j => !(below.getD i false && below.getD j false)
  | id i => below.getD i false
  | const b => b

end LevelGate

namespace LeveledCircuit

variable (C : LeveledCircuit)

/-- The number of levels. -/
def levels : ℕ := C.layers.length

/-- The number of wires at level `h` (`inputs` at level `0`). -/
def width (C : LeveledCircuit) : ℕ → ℕ
  | 0 => C.inputs
  | h + 1 => (C.layers.getD h []).length

/-- The size: the number of gates. -/
def size : ℕ := (C.layers.map List.length).sum

/-- Every gate reads only wires that exist at the level below. -/
def WellFormed : Prop :=
  ∀ h < C.levels, ∀ g ∈ C.layers.getD h [], ∀ i ∈ g.reads, i < C.width h

/-- The values of the wires at level `h`, on the inputs `x`. -/
def valuesAt (C : LeveledCircuit) (x : List Bool) : ℕ → List Bool
  | 0 => x
  | h + 1 => (C.layers.getD h []).map (LevelGate.eval (valuesAt C x h))

/-- **The circuit computes `f`** on inputs of length `inputs`: it is well formed, its top level has
exactly one wire, and that wire carries `f x`. -/
def Computes (f : List Bool → Bool) : Prop :=
  C.WellFormed ∧ C.width C.levels = 1 ∧
    ∀ x : List Bool, x.length = C.inputs → C.valuesAt x C.levels = [f x]

end LeveledCircuit

end LevelledHE

end
