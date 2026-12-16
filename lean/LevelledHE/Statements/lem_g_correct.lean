module

public import LevelledHE.Statements.cl_g_tagged

@[expose] public section

namespace LevelledHE.Statements

open Cslib.Probability LevelledHE.G
open LevelledHE.P2 (BooleanCircuit)

/-- `lem:g-correct`, paper-v3 g_levelled.tex at 42f397fa. For a fixed well-formed key
and input ciphertexts with the specified hidden shifts, the Eval-only error bound is
`2 exp(-100(v²+1))`. In the actual experiment the two additional terms are Setup failure
and the joint draw/Act coupling for KeyGen and all fresh encryptions. The bounds are
uniform over the circuit and inputs, and each experiment uses one fixed implementation
schedule at the paper's precision (L38, L41). -/
def lem_g_correct : Prop :=
  ∀ (F : ActionFamily) (p : Params), EvalParametersReady p → F.BoundsHoldAt p.b →
  ∀ (L : ℕ) (C : BooleanCircuit), C.depth ≤ L →
  ∀ schedule : EvalSchedule,
    let E := levelledScheme F
    (∀ (D : GroupAction p.b), F.ValidDescription D →
      ∀ s : LevelledLaneSetting p L C D,
        FixedSchedule.HasError (D := D) (schedule p.b D.pointBits D.pp) (actionError p.b) →
        let key := s.key.words
        let law := E.runEvalWithSchedule p.lam schedule key.evalKey C s.inputWords
        Pr[law, {r | E.decrypt p.lam key.secretKey r.2 ≠ C.eval s.bits}] ≤ levelledLaneError p) ∧
    (∀ bits : Fin C.1 → Bool,
      let inputs := List.ofFn bits
      E.HonestEvalImplementationsHaveError p.lam schedule L C inputs →
      ((E.correctnessGameWithSchedule p.lam schedule L C inputs).succProbability : ℝ) ≤
        levelledCorrectnessError p L C.1)

end LevelledHE.Statements
