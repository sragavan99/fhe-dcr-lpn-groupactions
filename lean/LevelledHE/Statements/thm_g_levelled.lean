module

public import LevelledHE.Statements.lem_g_correct
public import LevelledHE.Statements.lem_g_efficiency
public import LevelledHE.Statements.lem_g_secure

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Cslib.Probability LevelledHE.G
open LevelledHE.P2 (BooleanCircuit)
open scoped NNReal

/-- `thm:g-levelled`, paper-v3 intro.tex at 42f397fa. The scheme is `levelledScheme F`
(L59), with KeyGen sampling the description internally. Eval's semantic action for a valid
description comes from `F.description`. The installed schedule is `EvalSchedule.ofCoh F`.
The ciphertext width is chosen before the fixed hardness exponent. Quantum IND-CPA with
quantum advice uses only action DDH. A single negligible function, after fixing the
polynomial depth and arity bounds, works for all eligible circuits and their inputs under
fixed schedules at the paper's precision.
The ciphertext-width bound is independent of circuit size, arity and depth. Dec is
deterministic and depth-independent, and the key length is strict. At supported keys the
theorem-level Dec and Eval clocks are polynomial in the whole encoded input (D5, L60).
`lem_g_efficiency` bounds Dec in `λ` for any ciphertext at supported secret keys.
It bounds Eval in `λ + L + |C|` on formatted inputs at supported evaluation keys.
Eval efficiency is at the procedure level (L25). -/
def thm_g_levelled : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ F : ActionFamily,
    let E := levelledScheme F
    ∃ width : ℕ → ℕ,
      (∀ lam L, E.keyGen lam L = levelledKeyGen F (G.params lam) L) ∧
      E.Strict (fun lam => (G.params lam).b) ∧ LevelledWidthBound B width ∧
      (∀ (depths arities : ℕ → ℕ), PolynomiallyBounded depths → PolynomiallyBounded arities →
        ∃ error : ℕ → ℝ≥0, Negligible error ∧ ∀ᶠ lam : ℕ in Filter.atTop,
          ∀ (C : BooleanCircuit) (bits : List Bool) (schedule : EvalSchedule),
            C.depth ≤ depths lam → C.1 = arities lam → bits.length = C.1 →
            E.HonestEvalImplementationsHaveError lam schedule (depths lam) C bits →
            (E.correctnessGameWithSchedule lam schedule (depths lam) C bits).succProbability ≤ error lam) ∧
      ∀ εA : ℝ, DDHAssumption F εA → IsQuantumLevelledHE E width

end LevelledHE.Statements
