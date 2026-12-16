module

public import LevelledHE.Defs.LevelledMachines
public import LevelledHE.Defs.Template

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib

/-- `lem:efficiency`, paper-v2 p1_levelled.tex at f8b6d4a6. Fix a template and lane-circuit
generators satisfying `IsLaneCircuitGenerator` (L10′). One polynomial bounds the parameter
computation, KeyGen, Enc, Dec and Eval. The table is computed from unary `v = ⌈log(λ+2)⌉` and
includes the setup tests and all parameters except `ν_L` and the dictionary itself. The table
includes the dictionary size `J`. The proof is in paper-v2 app_params.tex at f8b6d4a6.

The machine certificates (D5, L14′, L16) give time `p(v)` for the table, time
`p((L+1)(λ+1))` for KeyGen with evaluation-key length at most `(L+1)p(λ)`, and time `p(λ)` for
Enc and Dec with keys from KeyGen. Dec takes any word. Eval's time certificate is
`p((L+1)²(|C|+1)(λ+1))` for keys from KeyGen, circuits of depth at most `L`, and all lists of
the prescribed arity whose words have at most `4t` bits (L17). Here `|C|` counts input wires and
gates. The same polynomial works across depths, once the generators are chosen.

L32 (owner, 2026-12-14) declares the Eval time claim Partial. The tape certificate uses the L17
domain. A program equality in `EfficiencyBounds` covers every input list by truncating each word
to `4t` bits on the ordinary branch and to one bit on the clear branch. The paper's word RAM is
given the lengths of the words and can skip directly to the next prefix. The original tape
encoding may require scanning the suffix to reach that prefix (paper-v2 prelims.tex at f8b6d4a6).
L14′ expresses the KeyGen and Eval times as polynomial bounds in the paper's quantities. -/
def lem_efficiency : Prop :=
  ∀ εD δ εL : ℝ, 0 < δ → δ < 1 → 0 < εD → 0 < εL →
  ∀ S : LevelledSetup, IsTemplate εD δ εL S.alpha S.theta S.delta' →
    IsLaneCircuitGenerator S.nandGen S.identGen →
    ∃ p : Polynomial ℕ, S.EfficiencyBounds p

end LevelledHE.Statements

end
