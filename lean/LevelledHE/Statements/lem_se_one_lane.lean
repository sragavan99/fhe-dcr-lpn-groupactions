module

public import LevelledHE.Defs.SE.LevelledLanes
public import CslibFrontier.Languages.Probabilistic.Notation

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability
open LevelledHE.SE

/-- `lem:se-one-lane`, short-exponent write-up s9_levelled.tex at a7d4e8d8.
Derive the input pairs using table zero, then use tables one through `Γ` for the circuit.
The output is always valid under the last exponent, with bit error strictly below `1/2048`
under capped lift coins. The table links use positions, so equal exponents are allowed. -/
def lem_se_one_lane : Prop :=
  ∀ lam : ℕ, SE.SetupTests lam →
    let p := SE.params lam
    let π := p.toTransitionParams
    ∀ N, IsModulus p.t N →
    ∀ (x : ℕ → ℕ), (∀ h ≤ p.Gamma + 1, x h < 2 ^ p.ell) →
    ∀ (tables : ℕ → SE.TransitionKey π),
      (∀ h ≤ p.Gamma, (tables h).Valid ∧ (tables h).pub.N = N ∧
        (tables h).src = x h ∧ (tables h).dst = x (h + 1)) →
    ∀ C : LeveledCircuit, C.WellFormed → C.levels = p.Gamma → C.inputs = p.ell →
      C.width p.Gamma = 1 → C.size ≤ p.H →
    let inputs := derivedInputs (tables 0).pub
    let inner := fun h => (tables (h + 1)).pub
    let bit := (C.valuesAt (List.ofFn (fun i : Fin p.ell => (x 0).testBit i.val))
      p.Gamma).getD 0 false
    (∀ coins : ℕ → ℕ → SE.SlotCoins π,
      ValidLane N (x (p.Gamma + 1))
        ((SE.runSlots inner C inputs coins p.Gamma).getD 0 (1, 1))) ∧
    Pr[ProbComp.eval (SE.DrawComp.run (SE.laneRun π p.Gamma inner C inputs)),
      {c | bitX N (x (p.Gamma + 1)) c ≠ bit}] < 1 / 2048

end LevelledHE.Statements

end
