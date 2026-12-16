module

public import LevelledHE.Defs.P2.Implementations
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-!
# Uniform generation of group-operation implementations

Paper-v2 p2_setup.tex at f625dadd, `def:prim-fourier` and `def:prim-action`.
The public description is supplied to one classical generator as a word.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib.Encoding Turing.MultiTapeTM

/-- The implementation generator reads the public word and the precision in unary. -/
abbrev encOperationGeneratorInput : List Bool × ℕ ↪ List Bool :=
  encProd Cslib.Encoding.encBits encUnary

/-- One deterministic machine computes a circuit description from `pp_b` and `1^e` for the
whole family. Its time on those inputs is polynomial in `b` and `e`. The predicate `correct`
checks that the output describes an implementation of error at most `2 ^ (-e)`. -/
def ActionFamily.HasOperationGenerator (F : ActionFamily)
    (correct : {b : ℕ} → GroupAction b → List Bool → ℝ → Prop) : Prop :=
  ∃ (generate : (List Bool × ℕ) → List Bool) (time space : (List Bool × ℕ) → ℕ)
    (bound : Polynomial ℕ),
    ComputableInTimeAndSpace generate encOperationGeneratorInput Cslib.Encoding.encBits time space ∧
    ∀ b (hb : 0 < b) e,
      let D := F.description b hb
      time (D.pp, e) ≤ bound.eval (b + e) ∧
        correct D (generate (D.pp, e)) (1 / (2 : ℝ) ^ e)

/-- The family has the Fourier primitive in the sense of `def:prim-fourier`. -/
def ActionFamily.HasFourier (F : ActionFamily) : Prop :=
  F.HasOperationGenerator (fun {b} D word ε =>
    ∃ I : CircuitImplementation b b 0,
      I.encode = word ∧
        (PrimitiveCode.fourier : PrimitiveCode b D.pointBits b b 0).HasError D rfl I ε)

/-- The family has coherent action in the sense of `def:prim-action`. -/
def ActionFamily.HasCoherentAction (F : ActionFamily) : Prop :=
  F.HasOperationGenerator (fun {b} D word ε =>
    let n := b + D.pointBits + D.pointBits
    ∃ I : CircuitImplementation n n 0,
      I.encode = word ∧
        (PrimitiveCode.action : PrimitiveCode b D.pointBits n n 0).HasError D rfl I ε)

/-- The two implementation-generation hypotheses required of the public group-action family. -/
def ActionFamily.HasOperations (F : ActionFamily) : Prop :=
  F.HasFourier ∧ F.HasCoherentAction

end LevelledHE.P2
