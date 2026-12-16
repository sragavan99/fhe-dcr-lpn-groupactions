module

public import LevelledHE.Defs.Amend.LaneInput
public import LevelledHE.Defs.Template

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Probability Cslib.Encoding Turing.MultiTapeTM

/-- `lem:lane-cost`, paper-v2 app_params.tex at f625dadd.
A single invocation of the frozen Lane on a well-formed evaluation key uses just the selected
layer. The local program with the same law is timed uniformly over supported bundle lengths
and layers, for the template and the fixed lane generators (L10′).

Declared (L52) under D5 and L14′. The machine clock is polynomial in `λ` and the encoded
length of the operand bundles. Word-RAM selection uses random access. The frozen list
encodings on a tape can require a scan to reach the chosen lane. The local key input contains
just the selected layer's data. -/
def lem_lane_cost : Prop :=
  ∀ (εD δ εL : ℝ) (S : LevelledSetup), IsTemplate εD δ εL S.alpha S.theta S.delta' →
    IsLaneCircuitGenerator S.nandGen S.identGen →
    ∃ p : Polynomial ℕ,
      let run := fun a : ℕ × EvalKey × Bool × List (List ℕ) =>
        (S.lane a.1 a.2.1 0 (if a.2.2.1 then .nand else .ident) a.2.2.2).run
      let encOperands := encList (encList encNat)
      let encInput := encProd encUnary (encProd encEvalKey (encProd encBool encOperands))
      TimedOn encInput encNat run
        (fun L : ℕ => {a | S.Tests a.1 ∧ ∃ ek i,
          i < L ∧ a.2.1 = ek.laneLayer i ∧
          (∃ keys ∈ (ProbComp.eval (S.keyGen a.1 L).run).support, keys.evk = .key ek) ∧
          a.2.2.2.length = (if a.2.2.1 then 2 else 1) ∧
          ∀ B ∈ a.2.2.2, (B.length = 1 ∨ B.length = nuL a.1 L) ∧
            ∀ c ∈ B, c < (ek.boundary.getD i 0) ^ 2})
        (fun _ a => p.eval (a.1 + (encOperands a.2.2.2).length)) ∧
      ∀ lam ek i (nand : Bool) operands,
        ProbComp.eval (run (lam, ek.laneLayer i, nand, operands)) =
          ProbComp.eval
            (S.lane lam ek i (if nand then .nand else .ident) operands).run

end LevelledHE.Statements

end
