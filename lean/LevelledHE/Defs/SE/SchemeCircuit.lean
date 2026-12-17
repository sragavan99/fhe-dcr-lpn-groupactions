module

public import LevelledHE.Lib.FHE.ClosedCircuit
public import CslibFrontier.Computability.Circuit.Encoding.Basic

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Circuits

/-- The outer gate types of `cons:se-levelled` and `cons:se-closed`. Constants are supplied as singleton bundles. -/
inductive SchemeGate where
  | nand
  | ident
  | const (bit : Bool)
  deriving DecidableEq

abbrev schemeSignature : Signature where
  Op := SchemeGate
  Arity
    | .nand => 2
    | .ident => 1
    | .const _ => 0

abbrev SchemeCircuit (m : ℕ) := Circuit schemeSignature m 1

def schemeInterpretation : Interpretation schemeSignature Bool
  | .nand, args => !(args 0 && args 1)
  | .ident, args => args 0
  | .const b, _ => b

/-- Reinterpret the last two NAND inputs as the leading constant gates. -/
def schemeWire {m k : ℕ} : Wire (m + 2) k → Wire m (k + 2)
  | .input i => if h : i.val < m then .input ⟨i.val, h⟩ else .gate ⟨i.val - m, by omega⟩
  | .gate i => .gate ⟨i.val + 2, by omega⟩

def schemeProgram {m : ℕ} : {k : ℕ} → Program nandSignature (m + 2) k →
    Program schemeSignature m (k + 2)
  | _, .empty => .gate (.gate .empty ⟨.const false, Fin.elim0⟩) ⟨.const true, Fin.elim0⟩
  | _, .gate p line => .gate (schemeProgram p) ⟨.nand, fun i => schemeWire (line.wires i)⟩

/-- The D6 wrapper's Part I Boolean-to-NAND compilation, with its two constant inputs
represented as constant gates of the scheme circuit. -/
def schemeOfBoolean {m : ℕ} (C : Circuit Boolean.signature m 1) : SchemeCircuit m :=
  let D := Lib.FHE.closedCircuit C
  ⟨schemeProgram D.program, schemeWire ∘ D.outputs⟩

def encSchemeGate : SchemeGate ↪ List Bool :=
  ⟨(fun
    | .nand => [false, false]
    | .ident => [false, true]
    | .const b => [true, b]), by
    intro a b h
    cases a <;> cases b <;> simp_all⟩

/-- The typed circuit encoding used in the Eval machine certificates. -/
def encSchemeCircuit : (Σ m, SchemeCircuit m) ↪ List Bool := Circuit.encCircuit encSchemeGate 1

end LevelledHE.SE

end
