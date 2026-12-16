module

public import LevelledHE.Defs.G.Procedures
public import CslibFrontier.Probability.PMF.Coin

@[expose] public section

namespace LevelledHE.Statements

open G Cslib.Quantum Cslib.Probability

/-- `lem:g-implement`, paper-v3 g_setup.tex at 42f397fa.
With a good tape the expanded circuit acts exactly on each encoded basis vector, including
zeroed work qubits. Across an adaptive run, the controller record and all remaining registers
have law `(1 - p)ϱ + pϱ′`, where `ϱ` is the exact-run law and `p ≤ M · 2^(-b²)`.
The tape outcomes enter the full measurement record, outside this controller projection. -/
def lem_g_implement : Prop :=
  ∀ (F : ActionFamily) (b : ℕ) (D : GroupAction b) (validDescription : F.ValidDescription D),
    CohBound F.coh (F.tapeBits b) D →
    (∀ (tape : List Bool) (good : F.GoodTape D tape),
      let circuit := F.coh (D.pp, tape)
      let formed := F.cohWellFormed b D.pp D tape validDescription good.1
      ∀ (g : D.Group) (x : D.Point) (w : P2.QWord D.pointBits),
        (circuit.unitary formed).val.mulVec
          (ket (circuit.initial (D.groupEncoding g) (D.pointEncoding x) w)).ofLp =
        (ket (circuit.initial (D.groupEncoding g) (D.pointEncoding x)
          (fun i => w i ^^ D.pointEncoding (D.act g x) i))).ofLp) ∧
    ∀ (α : Type) (proc : P2.Procedure b D.pointBits α) (M : ℕ),
      Program.OnlyAction proc.program → proc.program.maxOperations true ≤ M →
      proc.program.SupportedCalls D.toGroupAction proc.initialState →
      let ideal := Program.runController D .exact proc.program proc.initialState
      let installed := FixedSchedule.ofCoh F b D.pointBits D.pp (F.tapeBits b)
      let actual := Program.runController D installed proc.program proc.initialState
      ∃ (p : Set.Icc (0 : ℝ) 1) (bad : PMF (List Bool × α × P2.Density (P2.QWord proc.qubits))),
        (p : ℝ) ≤ M * actionError b ∧
          actual = (PMF.coin p).bind fun isBad => if isBad then bad else ideal

end LevelledHE.Statements
